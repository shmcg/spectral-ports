# Spectral ports over the two-element field

This Lean project develops the definitions behind the ports hypothesis in OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors* (Definition 11.1). The starting point is a matrix over the two-element field. The goal is to state an inequality about graphs.

## 1. Tensors

Fix a field $K$ and write $[d]=\{0,\ldots,d-1\}$. An **order-$r$ tensor** of shape $(d_1,\ldots,d_r)$ is a table of elements of $K$, given by a function

$$
T:[d_1]\times\cdots\times[d_r]\longrightarrow K.
$$

A vector is an order-one tensor, and an $m\times n$ matrix is an order-two tensor of shape $(m,n)$.

Let $V_i=K^{d_i}$ be the $i$th **factor**, with standard basis $e^{(i)}_a$ for $a\in[d_i]$. The pure tensors

$$
E_{(a_1,\ldots,a_r)}=e^{(1)}_{a_1}\otimes\cdots\otimes e^{(r)}_{a_r}
$$

form a basis of $V_1\otimes\cdots\otimes V_r$. The table $T$ represents the vector

$$
\sum_{(a_1,\ldots,a_r)\in[d_1]\times\cdots\times[d_r]}
T(a_1,\ldots,a_r)\,E_{(a_1,\ldots,a_r)}.
$$

Each entry of the table is the coefficient of its corresponding basis vector. In table form, $E_{(a_1,\ldots,a_r)}$ has a single $1$ at $(a_1,\ldots,a_r)$ and zeros everywhere else.

**Example (the matrix multiplication tensor).** The three factors correspond to the two inputs and the output. Each factor has $n^2$ indices, one for each pair of row and column indices. The entry $M_n((i,j),(k,\ell),(p,q))$ is $1$ if $i=p$, $j=k$, and $\ell=q$, and $0$ otherwise. Thus the entries with output index $(p,q)$ select the products $A_{pj}B_{jq}$ that are summed to compute $(AB)_{pq}$.

In Lean, [Tensor.lean](SpectralPorts/Tensor.lean) defines `OrderTensor K r` as a shape and a coefficient table with `r` numbered factors. Use `Tensor.ofCoeffs` to construct a tensor from its entries and `T.coeff x` to read an entry. Use `T.val` for the corresponding tensor product vector. The linear equivalence is `SiteTensor.coordinateEquiv` in [Sites.lean](SpectralPorts/Sites.lean).

### Worked examples over the two-element field

**A vector of length three.** Choosing $T(0)=1$, $T(1)=0$, and $T(2)=1$ gives the vector $(1,0,1)=E_0+E_2$. If $U=(0,1,1)$ on the same site, then $T+U=(1,1,0)$. The last coordinate vanishes because $1+1=0$ in $\mathbb{F}_2$.

**A two-by-three matrix.** Define $A$ to have value one on $(0,1)$ and $(1,2)$ and zero on the other four tuples. Using $i$ for the row and $j$ for the column gives

```math
A=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix}
  =E_{(0,1)}+E_{(1,2)}.
```

For example, $A(1,2)=1$. The reversed pair $(2,1)$ is outside the domain because the row index only takes the values 0 and 1. The matrix has six entries, so its ambient vector space has dimension six. Over $\mathbb{F}_2$ there are $2^6$ possible tensors of this shape, one for each assignment of six bits.

**A parity equation.** Use shape $(2,2,2)$ with indices $(i,j,k)$. Define $P(i,j,k)=1$ when $i+j=k$ in $\mathbb{F}_2$, and set it to zero otherwise. To display all eight coefficients, fix $k$ and tabulate the remaining two indices as a matrix, with $i$ indexing rows and $j$ indexing columns.

```math
k=0:\quad \begin{pmatrix}1&0\\0&1\end{pmatrix}
\qquad
k=1:\quad \begin{pmatrix}0&1\\1&0\end{pmatrix}.
```

For instance, $P(1,1,0)=1$ because $1+1=0$. Reading the ones from the two matrices gives the basis expansion

$$
P=E_{(0,0,0)}+E_{(1,1,0)}+E_{(0,1,1)}+E_{(1,0,1)}.
$$

Here $E_{(1,1,0)}$ corresponds to the product of the local basis vectors $e^{(1)}_1\otimes e^{(2)}_1\otimes e^{(3)}_0$. This product supplies one of the four terms in $P$.

## 2. Tensor operations

For restriction, grouped tensor product, and direct sum, fix a common set $S$ of factor labels for both tensors. Write $x_s$ for the index at factor $s$. The dimensions at a given label may differ.

**Restriction.** Write $A\preceq B$ if we can obtain $A$ from $B$ by applying one linear map at each factor. For a two-factor tensor this means $A=M B N^{\mathsf{T}}$ for some matrices $M,N$. In general, if $M_s$ is the matrix at factor $s$, the condition is

$$
A(x)=\sum_y B(y)\prod_{s\in S} M_s(x_s,y_s).
$$

The sum runs over the index tuples of $B$. Each $M_s$ has one row for each new index at $s$ and one column for each old index. All arithmetic here takes place in $K$.

Restriction is reflexive: the identity matrix at each factor witnesses $A\preceq A$. It is also transitive. If $N_s$ takes $C$ to $B$ locally and $M_s$ takes $B$ to $A$, their compofactor $M_sN_s$ at each factor witnesses $A\preceq C$. These are `Tensor.Restricts.refl` and `Tensor.Restricts.trans`.

**Grouped tensor product.** In $A\otimes B$, each factor receives a pair of indices $(x_s,y_s)$, one from each tensor. The coefficient at this tuple of pairs is $A(x)B(y)$. If the old dimensions at a factor are $a$ and $b$, the new dimension is $ab$. For matrices this operation is the Kronecker product.

In Lean, `Tensor.pairIndex A B (x,y)` pairs the indices at every factor. The theorem `Tensor.coeff_product` says that looking up this entry gives exactly `A.coeff x * B.coeff y`.

**Claim (restriction under products).** If $A\preceq A'$ and $B\preceq B'$, then $A\otimes B\preceq A'\otimes B'$. To see the local map, let $M_s$ and $N_s$ witness the two restrictions. At factor $s$, the new map has entry

$$
P_s((i,j),(u,v))=M_s(i,u)N_s(j,v).
$$

Summing over the old index pairs amounts to summing independently over a tuple for $A'$ and a tuple for $B'$. The restriction formula therefore factors into the product of the two original formulas, giving $A(x)B(y)$ as required. [Lean proof of `Tensor.Restricts.product`](SpectralPorts/Operations.lean)

**Direct sum.** In $A\oplus B$, each factor receives $a+b$ possible indices, divided into an $A$ block and a $B$ block. If every factor chooses its $A$ block, use the corresponding coefficient of $A$. If every factor chooses its $B$ block, use the coefficient of $B$. A mixed choice gives zero. For matrices this is the block diagonal matrix with blocks $A$ and $B$.

For a nonempty factor set, `Tensor.coeff_directSum_left` and `Tensor.coeff_directSum_right` recover the two original coefficient tables. The theorem `Tensor.coeff_directSum_mixed` gives zero as soon as one factor chooses the left block and another chooses the right. With no factors there is one empty tuple, and both blocks contribute to that entry. Thus the direct sum of scalars $a,b$ has coefficient $a+b$ (`Tensor.coeff_directSum_empty`).

**Contraction.** Choose one index of each tensor to pair. Let both indices range over $I=\{0,\ldots,d-1\}$. Let $P$ be the set of valid tuples for all remaining indices of the first tensor, and $Q$ the corresponding set for the second. Write the coefficient functions as $A:P\times I\to K$ and $B:I\times Q\to K$. Their contraction along the chosen indices is the tensor $C:P\times Q\to K$ defined by

$$
C(p,q)=\sum_{t\in I}A(p,t)B(t,q).
$$

The outer tuples $p$ and $q$ stay fixed during the sum. For two matrices this formula is matrix multiplication.

In vector-space terms, contraction uses a bilinear pairing $\beta:U\times V\to K$ on the two chosen factors. It sends $(p'\otimes u)\otimes(v\otimes q')$ to $\beta(u,v)(p'\otimes q')$ and extends linearly. The displayed sum uses the pairing that is one on matching basis indices and zero on distinct indices. When $V=U^*$, evaluation gives a pairing without choosing a basis: $\beta(u,\lambda)=\lambda(u)$.

## 3. Tensor networks

**Definition (tensor network with free indices).** Fix a field $K$. A finite tensor network consists of the following data.

1. A finite set $V$ of nodes, one for each tensor.
2. At each node $v$, a finite set $P_v$ of index slots. Name each slot by its node and its local name, so different nodes have disjoint slot sets. Each slot $p$ has a dimension $d_p$ and an index set $I_p=\{0,\ldots,d_p-1\}$. The tensor at $v$ is a function
   $$
   T_v:\prod_{p\in P_v} I_p\longrightarrow K.
   $$
3. A set $E$ of disjoint pairs of slots. Each pair $e=\{p,q\}$ is an internal edge and must satisfy $d_p=d_q$. Write $I_e=I_p=I_q$. Let $F$ be the set of slots that belong to no pair. These slots are the free indices.

The output is a tensor $C:\prod_{p\in F}I_p\to K$. To evaluate it, fix a free tuple $y=(y_p)_{p\in F}$. An internal assignment $x=(x_e)_{e\in E}$ chooses one value per edge. Together $x$ and $y$ determine the input at every slot: put $z_p=x_e$ if slot $p$ belongs to edge $e$, and $z_p=y_p$ if it is free. Then

$$
C(y)=\sum_{x\in\prod_{e\in E}I_e}\ \prod_{v\in V} T_v\bigl((z_p)_{p\in P_v}\bigr).
$$

Each summand is one field element. The two slots of an internal edge receive the same value because both read the same $x_e$. If $F$ is empty, the output has one coefficient, a scalar.

**Example (matrix multiplication).** Let $A$ be an $m\times n$ matrix and $B$ an $n\times r$ matrix. There are two nodes. Name their slots $(a,b)$ for $A$ (row, column) and $(c,d)$ for $B$ (row, column). Take $E=\{\{b,c\}\}$ and $F=\{a,d\}$. Fix a free tuple $(i,k)$. The single internal edge takes a value $j$ from 0 through $n-1$, giving the slot values $(i,j,j,k)$ in the order $a,b,c,d$. Substitution into the definition gives

$$
C(i,k)=\sum_{j=0}^{n-1} A(i,j)B(j,k)=(AB)(i,k).
$$

**Example (any finite graph).** Given a finite graph $G=(V,E)$, put a tensor at each vertex and give it one slot per incident edge end. For each edge $e$, pair its two slots and give them an index set $I_e$. Parallel edges have separate slots, and a loop uses two slots at the same vertex. The graph specifies the pairing. Choosing the index sets and the local tensors specifies the computation. With no free slots the value is

$$
Z_G=\sum_{x\in\prod_{e\in E} I_e}\prod_{v\in V}T_v(x\text{ on the slots at }v).
$$

**Example (marginalization in a graphical model).** Let $X,Y,Z$ be finite-valued random variables in a Markov chain. Write $\pi(x)$ for the initial distribution, $A(x,y)$ for the probability of moving from $x$ to $y$, and $B(y,z)$ for the probability of moving from $y$ to $z$. Their product is the joint probability of $(x,y,z)$.

Build a network with three tensors: the vector $\pi$, the matrix $A$, and the matrix $B$. Pair the $x$ slot of $\pi$ with the $x$ slot of $A$, pair the $y$ slot of $A$ with the $y$ slot of $B$, and leave $z$ free. Its output is a vector with one entry for each possible $z$:

$$
C(z)=\sum_y \left(\sum_x \pi(x)A(x,y)\right)B(y,z)=\Pr(Z=z).
$$

The inner contraction computes the marginal distribution of $Y$. The outer contraction uses that distribution to compute the marginal of $Z$. In this example the entries are real probabilities and each transition matrix has row sums one, so summing the remaining vector over $z$ gives one.

More generally, a factor graph may specify an unnormalized weight by multiplying local factors. If a variable occurs in several factors, an equality tensor makes all its occurrence slots agree. To retain that variable in the output, leave one extra slot on its equality tensor free. Contracting the internal slots then gives the unnormalized marginal on the retained variables. Summing over the free slots as well gives the partition function. Dividing by it gives the marginal probabilities whenever it is positive.

**Example (order ideals of a finite poset).** Put a bit at each element $p$, with 1 meaning that $p$ belongs to the chosen subset. For each cover $p\lessdot q$, put a two-slot tensor with value one if $x_q\le x_p$ and zero otherwise. This enforces downward closure: choosing $q$ requires choosing $p$. Covers suffice by transitivity. To implement the network, place an equality tensor at each element, with one slot for each incident cover, and connect each slot to the corresponding cover tensor. The equality tensor requires all copies of the element's bit to agree. An isolated element contributes a scalar 2 for its two choices. Over $\mathbb Q$ the full contraction counts order ideals.

**Example (edge labels on a simplicial complex).** Assign a bit $x_e$ to each edge of a finite simplicial complex. At each triangle with boundary edges $e,f,g$, put a three-slot tensor that accepts exactly when $x_e+x_f+x_g=0$ modulo two. Use an equality tensor at each edge to share its bit among the triangles containing it. An edge in no triangle contributes a scalar 2. Over $\mathbb Q$ the contraction counts the binary edge labelings satisfying every triangle equation, called 1-cocycles over $\mathbb F_2$. For a single filled triangle the count is four: any two bits determine the third. For its unfilled boundary the count is eight. These complexes have the same vertices and edges. The triangle tensor records the extra face.

### Application to counting satisfying assignments

**The contraction problem.** The input is a bipartite multigraph $G$ and a description of a tensor $T_v$ at each vertex. Each edge carries one bit. Write $\delta(v)$ for the ordered list of edges incident to $v$. Given an assignment $x$ of bits to all edges, the tuple $x|_{\delta(v)}$ selects one entry of $T_v$. The output is the single ring element

$$
Z=\sum_{x\in\{0,1\}^{E(G)}}\prod_{v\in V(G)}T_v(x|_{\delta(v)}).
$$

Direct evaluation visits all $2^{|E(G)|}$ edge assignments. The following algorithm computes the same sum.

**Boolean tensor contraction theorem (OpenAI, October 2026).** Fix positive constants $C,A,b$ and a polynomial bound on the number of vertices. Let $s\ge 2$ be an integer and $L$ the total bit length of the graph and tensor descriptions. Assume:

- The graph has at most $Cs$ edges, at most the specified polynomial in $s$ vertices, and maximum degree at most $\lceil s^{9/10}\rceil$.
- Tensor entries lie in the ring $R=(\mathbb Z/2^p\mathbb Z)[t]/(t^\ell)$ for integers $1\le p,\ell\le Cs$. An element is a polynomial of degree below $\ell$ with coefficients modulo $2^p$; multiplication discards terms of degree at least $\ell$.
- Given a vertex and a bit for each incident edge, a uniform procedure computes the selected entry from the input in at most $(s+L)^b 2^{A s^{9/10}}$ time and $(s+L)^b$ space.

Then a deterministic algorithm computes $Z$ exactly in $R$ using

$$
(s+L)^{O(1)}\,2^{O(s/\sqrt{\log s})}
$$

bit operations and $(s+L)^{O(1)}$ bits of space. The constants depend only on the fixed bounds above. “Boolean” specifies the two choices per edge. The parameter $p$ controls how much counting information the output retains.

**Applying the theorem to a formula.** Let a $k$-CNF have $n$ declared variables and $m$ clauses, with $k$ fixed. Give each clause its satisfaction table and require all occurrences of each variable to agree. To bound vertex degrees, implement each high-degree equality constraint by a tree of three-slot equality tensors. A common bit on the leaves extends uniquely to the tree. Subdivide each edge with a two-slot equality tensor to make the resulting graph bipartite. These steps preserve the count and give $O_k(n+m)$ edges with maximum degree at most $\max(k,3)$.

Take $s=n+m$, $p=n+1$, and $\ell=1$. Each satisfying assignment to the occurring variables contributes one. Multiply by $2^u$ for the $u$ unused variables. Since the total count is at most $2^n$, its residue modulo $2^{n+1}$ determines it exactly. At bounded clause density $m\le Dn$, the resulting time is $(n+m)^{O_{k,D}(1)}2^{O_{k,D}(n/\sqrt{\log n})}$. For arbitrary density, the paper uses a separate reduction to networks with $O_k(n\log\log n)$ edges and obtains time $(n+m)^{O_k(1)}2^{O_k(n\log\log n/\sqrt{\log n})}$. Both bounds use polynomial space. [Contraction theorem and SAT encodings in the paper](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex)

## 4. Spectral prices, placements, and wires

### Spectral points

**Definition (spectral point).** Fix a field $K$ and an order $r\ge 1$. A spectral point assigns a price to every order-$r$ tensor over $K$, across all shapes. Write $\mathcal T_r(K)$ for this collection.

A spectral point is a function $F:\mathcal T_r(K)\to\mathbb R_{\ge 0}$ that assigns a price to each tensor and satisfies the four axioms below. Equivalently, $F$ gives one function on each fixed-shape space. The axioms relate those functions across shapes. For instance, knowing $F(A)$ and $F(B)$ determines $F(A\oplus B)$, whose dimension at each factor is the sum of the corresponding dimensions of $A$ and $B$.

1. **Normalization.** Give every factor dimension one, so the array has just one entry. For the arrays $\mathbf{0}$ and $\mathbf{1}$ with entry zero and one, respectively, $F(\mathbf{0})=0$ and $F(\mathbf{1})=1$.
2. **Monotonicity.** If $A\preceq B$, then $F(A)\le F(B)$.
3. **Multiplication.** $F(A\otimes B)=F(A)F(B)$.
4. **Addition.** $F(A\oplus B)=F(A)+F(B)$.

**Example.** For order-two tensors, matrix rank over $K$ is a spectral point. Multiplying a matrix on the left and right cannot increase its rank. Ranks multiply under the Kronecker product and add under block diagonal sum. The same rank function accepts rectangular matrices of every shape over the fixed field. For instance, the two-by-two identity has value $2$.

### Binary wires

A **binary wire** is the order-two tensor with shape $(2,2)$ whose entry at $(i,j)$ is $1$ when $i=j$ and $0$ otherwise. In matrix form and in the tensor product basis, it is

$$
W=\begin{pmatrix}1&0\\0&1\end{pmatrix}
=e^{(1)}_0\otimes e^{(2)}_0+e^{(1)}_1\otimes e^{(2)}_1.
$$

### Wires on sites

We can name the factors by a finite set $S$ of **sites**. Give each site $s$ a dimension $m_s$ and write $X=\prod_{s\in S}[m_s]$ for the set of index tuples. Then a tensor of this shape is a function $T:X\to K$, or equivalently a vector in $\bigotimes_{s\in S}K^{m_s}$. Write $x_s$ for the index at site $s$ and $E_x$ for the basis vector indexed by $x\in X$.

Numbering the factors identifies these tensors with order-$|S|$ tensors, so a spectral point can price them. The site labels let us talk about which pair of points a wire connects.

We can name the factors by a finite set $S$ of **sites**. Give each site $s$ a dimension $m_s$ and write $X=\prod_{s\in S}[m_s]$ for the set of index tuples. Then a tensor of this shape is a function $T:X\to K$, or equivalently a vector in $\bigotimes_{s\in S}K^{m_s}$. Write $x_s$ for the index at site $s$ and $E_x$ for the basis vector indexed by $x\in X$.

To place a binary wire between distinct sites $u,v\in S$, put its two factors at $u$ and $v$ and give every other site dimension one. The resulting tensor $W_{uv}$ has entry $W(x_u,x_v)$ at $x\in X$. The sole index at each other site is $0$.

**Example (a path of wires).** In a tensor-network diagram, each node represents a tensor and each edge joining two nodes specifies a pair of indices to contract. In the graph tensor of the path $a-b-c$, the vertices instead name sites, and each edge supplies a wire tensor. Write $W(i,j)$ for the wire coefficient on bits $i,j$. Before any contraction, the path tensor has entries

$$
T\bigl(i,(j,k),\ell\bigr)=W(i,j)W(k,\ell).
$$

The pair $(j,k)$ is one local index at $b$ with four possible values. For instance, $T(0,(0,1),1)=1$: each wire has equal bits at its own endpoints. Grouping the bits at $b$ leaves this entry available. Pairing them for contraction makes a further choice. It yields

$$
C(i,\ell)=\sum_{t=0}^1 T\bigl(i,(t,t),\ell\bigr)=W(i,\ell).
$$

Only the middle pairs $(0,0)$ and $(1,1)$ enter this sum. Thus the same path gives a three-site tensor when we group its wire indices and a single wire between its endpoints when we contract the middle pair.

**Contraction at site $b$.** We first give the three-site case of the [general contraction operation](#2-tensor-operations). Let the sites be $a,b,c$, in that order. Let $A$ have shape $(2,2,1)$ and $B$ have shape $(1,2,2)$. Write $A(i,j)$ for $A(i,j,0)$ and $B(k,\ell)$ for $B(0,k,\ell)$. Define $A\star_b B$ to be the tensor of shape $(2,1,2)$ with entries

$$
(A\star_b B)(i,0,\ell)
:=\sum_{t\in\{0,1\}} A(i,t)\,B(t,\ell).
$$

The outer indices $i$ and $\ell$ are fixed. The sum runs over the two ways to give the middle indices $j$ and $k$ a common value $t$. After summing, site $b$ has dimension one, so its only index is zero.

**Example (joining two wires).** Take $A=W_{ab}$ and $B=W_{bc}$. The product $W_{ab}(i,t)W_{bc}(t,\ell)$ is one precisely when $i=t=\ell$. If $i=\ell$, exactly one value of $t$ contributes one. If $i\ne\ell$, both terms are zero. These are exactly the coefficients of the wire from $a$ to $c$, so

$$
W_{ab}\star_b W_{bc}=W_{ac}.
$$

**Lean theorem.** `Tensor.wire_restricts_product` expresses this calculation as $W_{ac}\preceq W_{ab}\otimes W_{bc}$. The right side is the resource: two wires. The left side is what the local maps produce. The helper lemma `Tensor.sum_wire` says that when a sum is weighted by a wire, only the two assignments indexed by its shared bit contribute. Applying it once per wire leaves two bits at $b$. Testing equality there leaves precisely the single sum over $t$ above. [Wire.lean](SpectralPorts/Wire.lean)

**Definition (wire distance).** Fix a spectral point $F$ and let $W_{ij}$ be the [binary wire](#binary-wires) between sites $i$ and $j$. Its **wire distance** in unit scale is $d_F(i,j)=\log_2 F(W_{ij})$, with $d_F(i,i)=0$ by definition. The logarithm is defined because projecting both ends onto their zero-index coordinates restricts the wire to $\mathbf{1}$. Monotonicity gives $F(W_{ij})\ge 1$. For the two-site rank example, the distance between the sites is $\log_2 2=1$. The prices of the wires give the geometry on $S$. A placement then uses that geometry to assign distances to graph vertices.

**Definition (spectral placement).** A placement of a vertex set $V$ is a triple $(S,F,f)$ consisting of a finite site set $S$, a spectral point $F$ on $S$, and a function $f:V\to S$. This gives the vertex pair $u,v$ the distance $d(u,v)=d_F(f(u),f(v))$. Several vertices can occupy one site.

For a tensor network with node set $V$, this gives a placement of its nodes. Evaluating their distances requires only the node assignment and the spectral point. The local tensors and paired slots specify a separate operation, network contraction. In the ports hypothesis below, $V$ is the vertex set of a graph, and its edges specify which vertex pairs enter the edge energy. The definition also gives distances for pairs with no edge between them.

### Strassen metrics and expanders

**Definition (Strassen metric).** A Strassen metric on a finite set $V$ over $K$ is a distance function induced by a spectral placement of $V$. In other words, choose a finite site set $S$, a spectral point $F$ over $K$ on those sites, and a map $f:V\to S$. Then

$$
d(u,v)=d_F\bigl(f(u),f(v)\bigr).
$$

We include pseudometrics in this definition, since distinct vertices can be placed at the same site.

**Example (cut metrics over any field).** Partition the sites into two nonempty sets $A$ and $B$. Use the rank of the matrix flattening across $A\mid B$ as the spectral point. The rows of this matrix are indexed by tuples on $A$, and the columns by tuples on $B$. Local maps act by left and right matrix multiplication, the grouped product becomes a Kronecker product up to reindexing, and direct sum gives a block diagonal matrix, with possible zero rows and columns. Hence matrix rank satisfies the spectral-point axioms.

A wire crossing $A\mid B$ flattens to the two-by-two identity, so its price is $2$. A wire with both ends on the same side flattens to a rank-one matrix, so its price is $1$. The resulting distance is $1$ across the cut and $0$ within each side. In particular, any bipartition of $V$ gives a Strassen metric by placing all vertices on each side at a common site.

**Example (weighted singleton cuts over $\mathbb C$).** On a site set $S$ with at least three sites, give each singleton cut $\{s\}\mid S\setminus\{s\}$ weight $\theta_s$, where the weights sum to one. Christandl, Vrana, and Zuiddam’s quantum functional for these weights is a spectral point. For a single wire, the entropy across a cut is at most one bit if the cut separates its ends and zero otherwise. The original normalized wire attains these bounds simultaneously. Thus $d_F(u,v)=\theta_u+\theta_v$ for distinct sites $u,v$. [Universal points in the asymptotic spectrum of tensors](https://arxiv.org/abs/1709.07851)

For example, take the three singleton cuts on $S=\{a,b,c\}$ with equal weights. Each pair of distinct sites is separated by two cuts, giving the equilateral metric with distance $2/3$.

**Example (points on the real line).** Take sites $x_1<\cdots<x_r$ on $\mathbb R$, with $r\ge 2$. Give the prefix cut after $x_i$ weight

$$
\theta_i=\frac{x_{i+1}-x_i}{x_r-x_1}.
$$

The prefix cuts are nested, hence pairwise noncrossing. Vrana and Zuiddam's noncrossing upper quantum functional gives a complex spectral point whose log wire prices are the total weights of the separating cuts. For $a<b$, the cuts separating $x_a$ from $x_b$ are exactly those after $x_a,\ldots,x_{b-1}$. Thus

$$
d_F(x_a,x_b)=\sum_{i=a}^{b-1}\theta_i
=\frac{x_b-x_a}{x_r-x_1}.
$$

This realizes the ordinary line distance divided by the diameter. The same construction works over $\mathbb R$ by evaluating the complex spectral point on real tensors after extending scalars. Graph vertices can share a site if they have the same coordinate. [Vrana and Zuiddam, Corollary 6.15](https://arxiv.org/abs/2611.34664)

**Definition (Strassen expander).** A finite regular symmetric multigraph $G=(V,E)$ is a Strassen expander over $K$ with expansion $\gamma>0$ if every Strassen metric $d$ on $V$ over $K$ satisfies

$$
\mathbb E_{(u,v)\sim E}\bigl[d(u,v)^2\bigr]
\ \ge\
\gamma\,\mathbb E_{u,v\sim V}\bigl[d(u,v)^2\bigr].
$$

The left expectation samples a uniformly random directed edge, counting multiplicity. The right expectation samples two vertices independently and uniformly.

#### Which expansion tests does this include?

| Geometry of the placement | Expansion test |
| --- | --- |
| Two sites at distance $1$ | **Cut expansion.** The probability that an edge crosses a cut is at least $\gamma$ times the probability that two independent uniform vertices are separated by it. Flattening rank gives this test over any field. |
| The real line | **Spectral expansion.** Requiring the inequality for all real-valued functions on the vertices gives the normalized Laplacian spectral-gap inequality, with constant $\gamma$ in the expectation convention above. Over $\mathbb R$ and $\mathbb C$, normalized line metrics give these tests directly. |
| Hilbert space | **Hilbert-space expansion.** Summing the real-line inequalities over coordinates gives the same spectral-gap bound for Hilbert-valued placements. |
| Weighted trees | **Tree-valued expansion.** Each tree edge defines a cut of the sites. These cuts are pairwise noncrossing, so over $\mathbb R$ and $\mathbb C$ the same construction as for the real line gives tree distance up to scale. The inequality uses the square of the full tree distance. [Vrana and Zuiddam, Corollary 6.15](https://arxiv.org/abs/2611.34664) |

A common scaling of distances cancels from the inequality. In the tree test, squaring the sum of the edge weights introduces cross terms for pairs of vertices separated by two cuts. Summing the individual cut inequalities only accounts for the squares of the individual cut distances.

### The ports hypothesis

The field $K$ **has ports** if there exist a degree bound $D$ and a constant $\gamma>0$ such that, for every $N$, there is a Strassen expander over $K$ on at least $\max(2,N)$ vertices with positive degree at most $D$ and expansion $\gamma$.

In Lean, `F2HasPorts` specializes `HasPorts` to $K=\mathbb F_2$. The definition uses `IsStrassenExpander` with the same expansion constant $\gamma$ as above.

#### What would rule out Strassen expanders?

To refute ports over $K$, for every degree bound $D$ and every $\varepsilon>0$ one must show that every sufficiently large regular graph of positive degree at most $D$ admits a Strassen metric over $K$ with positive mean squared pair distance and

$$
\frac{\mathbb E_{(u,v)\sim E}[d(u,v)^2]}
     {\mathbb E_{u,v\sim V}[d(u,v)^2]}
<\varepsilon.
$$

On a family with a uniform spectral gap, cuts, real-line distances, and Hilbert distances all give ratios bounded away from zero. Any obstruction on such a family must come from Strassen metrics whose squared distances cannot be controlled by the ordinary spectral-gap inequality with a uniform constant.

### Reading the code

| Definitions above | Lean declarations |
| --- | --- |
| Tensor definition and coefficient operations | [Tensor.lean](SpectralPorts/Tensor.lean), [Operations.lean](SpectralPorts/Operations.lean) |
| Tensor networks and contraction | [Network.lean](SpectralPorts/Network.lean) |
| Spectral point on numbered factors | [SpectralPoint.lean](SpectralPorts/SpectralPoint.lean) |
| Binary wires and the wire restriction theorem | [Wire.lean](SpectralPorts/Wire.lean) |
| Wire distances, spectral placements, Strassen metrics | [Placement.lean](SpectralPorts/Placement.lean) |
| Regular multigraphs, Strassen expanders, ports | [Ports.lean](SpectralPorts/Ports.lean) |

The project currently states the hypothesis. With Elan installed, build from the repository root with `lake update`, `lake exe cache get`, and `lake build`, in that order.
