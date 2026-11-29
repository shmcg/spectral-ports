# Spectral ports over the two-element field

This Lean project develops the definitions behind the ports hypothesis in OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors* (Definition 11.1). The starting point is a matrix over the two-element field. The goal is to state an inequality about graphs.

## 1. Tensors, sites and wires

**Definition.** Let $K$ be a field. Let $S$ be a finite set whose elements are called *sites*. We label each $s \in S$ with dimension $m_s$ via a function $m: S \to \mathbb{N}$. Define the set of *valid index tuples* with respect to $S$ and $m$, denoted $X = X(S, m)$, by

$$
X = \lbrace x:S\to\mathbb{N}\mid x(s) < m_s\text{ for every }s\in S\rbrace.
$$

Write $x_s=x(s)$. In coordinates, a **tensor** of this shape is specified by its coefficient function $T:X\to K$. Intrinsically it is a vector in the tensor product of the site spaces. The isomorphism below proves that these descriptions agree. 

**Example (a square matrix).** An $n\times n$ matrix over $K$ has two sites, row and column. Its dimension function assigns $n$ to each site, so its shape is $(n,n)$. Writing a valid tuple as $(i,j)$, the matrix is the function that sends $(i,j)$ to its entry in row $i$ and column $j$. The valid indices satisfy $0\le i<n$ and $0\le j<n$. For example, a $2\times 2$ matrix has indices 0 and 1 at each site. Counting from 0 through $n$ inclusive would give $n+1$ choices per site.

**Example (the matrix multiplication tensor).** Fix $n\ge 1$. The tensor $M_n$ describes multiplication of two $n\times n$ matrices over $K$. It has three sites: the first input, the second input, and the output. An index at each site names one matrix entry, so it is convenient to label it by a pair $(i,j)$ of row and column indices. There are $n^2$ choices per site, giving shape $(n^2,n^2,n^2)$. In the numbered-index convention above, the pair $(i,j)$ is index $ni+j$.

The coefficient at a tuple of three such pairs answers a specific question: does the product of the selected input entries contribute to the selected output entry? The matrix product rule gives

$$
M_n\bigl((i,j),(k,\ell),(p,q)\bigr)=
\begin{cases}
1 & \text{if } i=p,\ j=k,\ \ell=q,\\
0 & \text{otherwise}.
\end{cases}
$$

For example, take $n=2$ and fix the output index $(0,1)$. Exactly two input pairs have coefficient one: first entry $(0,0)$ with second entry $(0,1)$, and first entry $(0,1)$ with second entry $(1,1)$. Multiplying the indicated entries and adding gives

$$
(AB)_{01}=A_{00}B_{01}+A_{01}B_{11}.
$$

The coefficients of $M_n$ depend only on $n$ and the field. The same tensor gives the multiplication rule for every choice of input matrices $A,B$.


**The square-matrix example in Lean.** The declaration in [Tensor.lean](SpectralPorts/Tensor.lean) packages the shape and a vector in its indexed tensor product:

```lean
structure Tensor (K : Type) [Field K] (S : Type*) where
  dim : S → ℕ
  val : SiteTensor K dim
```

Here `S` is the type of site labels. Given a subset `U : Set S`, its elements form the site type `↥U`. If the original shape is `m : S → ℕ`, its shape on those sites is `fun u : U => m u.val`. For a tensor `T`, the number `T.dim i` is the dimension at site `i`. A valid tuple `x` assigns to each site `i` a coordinate `x i : Fin (T.dim i)`. The type records the bound at that particular site. Reading the entry at the whole tuple is written `T.coeff x`.

The following Lean example defines the $n\times n$ identity matrix over the two-element field for every natural number $n$. The two site labels are row and column.

```lean
import SpectralPorts

open SpectralPorts

inductive MatrixSite where
  | row | column
  deriving DecidableEq, Fintype

noncomputable def identityTensor (n : ℕ) : Tensor (ZMod 2) MatrixSite :=
  Tensor.ofCoeffs (fun _ => n) (fun x => if x .row = x .column then 1 else 0)

example (n : ℕ) (x : MatrixSite → Fin n) :
    (identityTensor n).coeff x = (if x .row = x .column then 1 else 0) := by
  simp [identityTensor]
```

The shape `fun _ => n` gives each site $n$ possible indices. Thus `x .row` selects the row and `x .column` selects the column. The simplifier uses `Tensor.coeff_ofCoeffs`, the coordinate round-trip theorem.

**Claim.** Fix the field $K$, the sites, and their dimensions, so that the set $X$ of valid tuples is fixed. The tensors of this shape form the vector space $K^X$ of all functions from $X$ to $K$, with pointwise addition and scalar multiplication.

**Proof.** In coordinates, a tensor of this shape is represented by a function $T:X\to K$. For tensors $T,U$ and a scalar $a\in K$, define

$$
(T+U)(x)=T(x)+U(x),\qquad (aT)(x)=a\,T(x).
$$

Both right-hand sides belong to $K$ for each $x\in X$, so these formulas again define tensors of the same shape. The zero tensor is the constant function $0_X(x)=0$, and the additive inverse of $T$ is the function $(-T)(x)=-T(x)$.

Two functions on $X$ are equal if their values agree at every $x\in X$. Thus we can check each vector-space axiom at a single arbitrary $x$. For example, distributivity follows from the field law in $K$:

$$
(a(T+U))(x)=a(T(x)+U(x))=aT(x)+aU(x)=(aT+aU)(x).
$$

The same pointwise check gives associativity and commutativity of addition, the zero and inverse laws, distributivity in the scalar argument, compatibility of scalar multiplication with multiplication in $K$, and the identity law $1T=T$. These are all the vector-space axioms. $\square$

**Lean proof (fixed shape).** Fix `m` once and give the valid tuples a name. The following snippets use `import Mathlib`.

```lean
abbrev IndexTuple {S : Type*} (m : S → ℕ) :=
  (i : S) → Fin (m i)

example (K : Type) [Field K] {S : Type*} (m : S → ℕ) :
    Module K (IndexTuple m → K) := inferInstance
```

Lean calls a vector space over a field a `Module`. The argument to `inferInstance` is implicit: Lean reads the goal and finds the existing pointwise module structure on functions. This applies to the type of coefficient tables for this particular `m`. The bundled type `Tensor K S` also allows other shapes. To prove a particular equality of tables pointwise, use `funext x` to reduce the goal to equality of their entries at `x`.

**Claim (standard basis).** For each $x\in X$, define $E_x:X\to K$ by setting $E_x(y)=1$ if $y=x$ and $E_x(y)=0$ otherwise. The functions $E_x$ form a basis of $K^X$. Every tensor $T$ has the unique expansion

$$
T=\sum_{x\in X}T(x)E_x.
$$

**Proof.** Evaluate a linear combination with coefficients $a_x\in K$ at any $y\in X$. The only surviving term is the one indexed by $y$, so its value is $a_y$. Hence the combination equals $T$ exactly when $a_y=T(y)$ for every $y$. This proves existence and uniqueness. $\square$

For a matrix of dimensions 2 by 3, these are the six matrices with a single one. The coefficient of the basis matrix with its one in row $i$ and column $j$ is precisely the entry $T(i,j)$.

**Lean proof (standard basis).** Mathlib packages linear independence and spanning together in the type `Basis`. For any finite index type `X`, the following term supplies both parts of the claim.

```lean
example (K X : Type) [Field K] [Fintype X] [DecidableEq X] :
    Basis X K (X → K) := Pi.basisFun K X
```

Read `Basis X K (X → K)` as “a basis indexed by `X`, over scalars `K`, for the space `X → K`.” Take `X := IndexTuple m`. Applied to `x`, this basis gives the single-entry function at `x`. For a basis `b`, `b.repr T` gives the coordinates of `T`. Here its coordinate at `x` is just `T x`, exactly the coefficient appearing in the displayed expansion.

**Claim (tensor product over the sites).** Write $I_s$ for the valid indices at site $s$, so $X=\prod_{s\in S}I_s$. Let $V_s=K^{I_s}$ be the space of functions $I_s\to K$. There is a canonical linear isomorphism

$$
\Phi:\bigotimes_{s\in S}V_s\longrightarrow K^X,
\qquad
\Phi\left(\bigotimes_{s\in S}v_s\right)(x)=\prod_{s\in S}v_s(x_s).
$$

In words, choose a function $v_s$ at each site. To get a single value at the tuple $x$, evaluate each function at its own coordinate and multiply the answers. For two sites, this gives the outer product matrix with entries $u(i)v(j)$.

**Proof.** The formula is linear in each local vector when all the others are held fixed. By the defining property of the tensor product, it gives a linear map $\Phi$. For each $j\in I_s$, let $e^{(s)}_j$ be the local basis function equal to one at $j$ and zero elsewhere. Then

$$
\Phi\left(\bigotimes_{s\in S}e^{(s)}_{x_s}\right)(y)
=\prod_{s\in S}e^{(s)}_{x_s}(y_s)=E_x(y).
$$

Indeed, the product equals one precisely when $y_s=x_s$ at every site. Thus $\Phi$ sends the tensor products of the local basis vectors, which form a basis of its domain, bijectively onto the standard basis of $K^X$. It is therefore an isomorphism. $\square$

**Lean proof.** In [Sites.lean](SpectralPorts/Sites.lean), `SiteTensor.coordinateEquiv` gives the linear equivalence for every shape. Its forward map extends the product-of-entries formula by the universal property. Its inverse sends each single-entry basis function to the corresponding pure tensor. The inverse laws follow by checking these maps on the coordinate basis and on tuples of local basis vectors, respectively. The theorem `SiteTensor.coordinateEquiv_tprod` states the displayed formula on pure tensors.

### Binary wires

**Definition.** Fix a field $K$, a finite set of sites $S$, and distinct endpoints $u,v\in S$. Give $u$ and $v$ dimension two and every other site dimension one. The **binary wire** $W_{uv}:X\to K$ is the tensor defined by

$$
W_{uv}(x)=
\begin{cases}
1 & \text{if } x_u=x_v,\\
0 & \text{if } x_u\ne x_v.
\end{cases}
$$

Here $x_u$ and $x_v$ each range over the bits 0 and 1. Every other coordinate can only be 0.

**Example (a wire on two sites).** Let the two sites be $u$ and $v$. Each has dimension two, so the wire has shape $(2,2)$. The row index is the bit at $u$, and the column index is the bit at $v$. In row and column order 0, 1, the coefficient matrix is

```math
W_{uv} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}.
```

This is the two-by-two identity matrix. Its diagonal entries are one because the endpoint bits agree. Its standard basis expansion is

$$
W_{uv} = E_{(0,0)} + E_{(1,1)}.
$$

**Contraction at site $b$.** We first give the three-site case of the [general contraction operation](#tensor-operations). Let the sites be $a,b,c$, in that order. Let $A$ have shape $(2,2,1)$ and $B$ have shape $(1,2,2)$. Write $A(i,j)$ for $A(i,j,0)$ and $B(k,\ell)$ for $B(0,k,\ell)$. Define $A\star_b B$ to be the tensor of shape $(2,1,2)$ with entries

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

### Worked examples over the two-element field

**One site of dimension three.** Let the site be $a$. A valid tuple is determined by the single integer $x(a)$, which can be 0, 1, or 2. Write $T(j)$ for the value of $T$ on the tuple with $x(a)=j$. Choosing $T(0)=1$, $T(1)=0$, and $T(2)=1$ gives the vector $(1,0,1)=E_0+E_2$. If $U=(0,1,1)$ on the same site, then $T+U=(1,1,0)$. The last coordinate vanishes because $1+1=0$ in $\mathbb{F}_2$.

**Two sites of different dimensions.** Let site $a$ have dimension two and site $b$ have dimension three. Write $(i,j)$ for the function $x$ with $x(a)=i$ and $x(b)=j$. Define $A$ to have value one on $(0,1)$ and $(1,2)$ and zero on the other four tuples. Using $i$ for the row and $j$ for the column gives

```math
A=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix}
  =E_{(0,1)}+E_{(1,2)}.
```

For example, $A(1,2)=1$. The reversed pair $(2,1)$ is outside the domain because site $a$ only allows indices 0 and 1. The matrix has six entries, so its ambient vector space has dimension six. Over $\mathbb{F}_2$ there are $2^6$ possible tensors of this shape, one for each assignment of six bits.

**Three sites encoding a parity equation.** Let $a,b,c$ each have dimension two. Write their indices in that order as $(i,j,k)$. Define $P(i,j,k)=1$ when $i+j=k$ in $\mathbb{F}_2$, and set it to zero otherwise. To display all eight coefficients, fix $k$ and tabulate the remaining two indices as a matrix, with $i$ indexing rows and $j$ indexing columns.

```math
k=0:\quad \begin{pmatrix}1&0\\0&1\end{pmatrix}
\qquad
k=1:\quad \begin{pmatrix}0&1\\1&0\end{pmatrix}.
```

For instance, $P(1,1,0)=1$ because $1+1=0$. Reading the ones from the two matrices gives the basis expansion

$$
P=E_{(0,0,0)}+E_{(1,1,0)}+E_{(0,1,1)}+E_{(1,0,1)}.
$$

Here $E_{(1,1,0)}$ corresponds to the product of the local basis vectors $e^{(a)}_1\otimes e^{(b)}_1\otimes e^{(c)}_0$. This product supplies one of the four terms in $P$.

### Tensor operations

In each definition the tensors have the same set of sites. Their local dimensions may differ.

**Restriction.** Write $A\preceq B$ if we can obtain $A$ from $B$ by applying one linear map at each site. For a two-site tensor this means $A=M B N^{\mathsf{T}}$ for some matrices $M,N$. In general, if $M_s$ is the matrix at site $s$, the condition is

$$
A(x)=\sum_y B(y)\prod_{s\in S} M_s(x_s,y_s).
$$

The sum runs over the index tuples of $B$. Each $M_s$ has one row for each new index at $s$ and one column for each old index. All arithmetic here takes place in $K$.

Restriction is reflexive: the identity matrix at each site witnesses $A\preceq A$. It is also transitive. If $N_s$ takes $C$ to $B$ locally and $M_s$ takes $B$ to $A$, their composite $M_sN_s$ at each site witnesses $A\preceq C$. These are `Tensor.Restricts.refl` and `Tensor.Restricts.trans`.

**Grouped tensor product.** In $A\otimes B$, each site receives a pair of indices $(x_s,y_s)$, one from each tensor. The coefficient at this tuple of pairs is $A(x)B(y)$. If the old dimensions at a site are $a$ and $b$, the new dimension is $ab$. For matrices this operation is the Kronecker product.

In Lean, `Tensor.pairIndex A B (x,y)` pairs the indices at every site. The theorem `Tensor.coeff_product` says that looking up this entry gives exactly `A.coeff x * B.coeff y`.

**Claim (restriction under products).** If $A\preceq A'$ and $B\preceq B'$, then $A\otimes B\preceq A'\otimes B'$. To see the local map, let $M_s$ and $N_s$ witness the two restrictions. At site $s$, the new map has entry

$$
P_s((i,j),(u,v))=M_s(i,u)N_s(j,v).
$$

Summing over the old index pairs amounts to summing independently over a tuple for $A'$ and a tuple for $B'$. The restriction formula therefore factors into the product of the two original formulas, giving $A(x)B(y)$ as required. [Lean proof of `Tensor.Restricts.product`](SpectralPorts/Operations.lean)

**Direct sum.** In $A\oplus B$, each site receives $a+b$ possible indices, divided into an $A$ block and a $B$ block. If every site chooses its $A$ block, use the corresponding coefficient of $A$. If every site chooses its $B$ block, use the coefficient of $B$. A mixed choice gives zero. For matrices this is the block diagonal matrix with blocks $A$ and $B$.

For a nonempty site set, `Tensor.coeff_directSum_left` and `Tensor.coeff_directSum_right` recover the two original coefficient tables. The theorem `Tensor.coeff_directSum_mixed` gives zero as soon as one site chooses the left block and another chooses the right. With no sites there is one empty tuple, and both blocks contribute to that entry. Thus the direct sum of scalars $a,b$ has coefficient $a+b$ (`Tensor.coeff_directSum_empty`).

**Contraction.** Choose one index of each tensor to pair. Let both indices range over $I=\{0,\ldots,d-1\}$. Let $P$ be the set of valid tuples for all remaining indices of the first tensor, and $Q$ the corresponding set for the second. Write the coefficient functions as $A:P\times I\to K$ and $B:I\times Q\to K$. Their contraction along the chosen indices is the tensor $C:P\times Q\to K$ defined by

$$
C(p,q)=\sum_{t\in I}A(p,t)B(t,q).
$$

The outer tuples $p$ and $q$ stay fixed during the sum. For two matrices this formula is matrix multiplication. In the [two-wire example](#binary-wires), $d=2$ and the two chosen indices belong to the middle site. Keeping that site with dimension one gives the equivalent notation $C(i,0,\ell)$.

In vector-space terms, contraction uses a bilinear pairing $\beta:U\times V\to K$ on the two chosen factors. It sends $(p'\otimes u)\otimes(v\otimes q')$ to $\beta(u,v)(p'\otimes q')$ and extends linearly. The displayed sum uses the pairing that is one on matching basis indices and zero on distinct indices. When $V=U^*$, evaluation gives a pairing without choosing a basis: $\beta(u,\lambda)=\lambda(u)$.

### Tensor networks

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

**Example (a path of wires).** In a tensor-network diagram, each node represents a tensor and each edge joining two nodes specifies a pair of indices to contract. In the graph tensor of the path $a-b-c$, the vertices instead name sites, and each edge supplies a wire tensor. Write $W(i,j)$ for the wire coefficient on bits $i,j$. Before any contraction, the path tensor has entries

$$
T\bigl(i,(j,k),\ell\bigr)=W(i,j)W(k,\ell).
$$

The pair $(j,k)$ is one local index at $b$ with four possible values. For instance, $T(0,(0,1),1)=1$: each wire has equal bits at its own endpoints. Grouping the bits at $b$ leaves this entry available. Pairing them for contraction makes a further choice. It yields

$$
C(i,\ell)=\sum_{t=0}^1 T\bigl(i,(t,t),\ell\bigr)=W(i,\ell).
$$

Only the middle pairs $(0,0)$ and $(1,1)$ enter this sum. Thus the same path gives a three-site tensor when we group its wire indices and a single wire between its endpoints when we contract the middle pair.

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

#### Application to counting satisfying assignments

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

**Applying the theorem to a formula.** Let a $k$-CNF have $n$ declared variables and $m$ clauses, with $k$ fixed. Give each clause its satisfaction table and require all occurrences of each variable to agree. To bound vertex degrees, implement each high-degree equality constraint by a tree of three-slot equality tensors. A common bit on the leaves extends uniquely to the tree. Subdivide each edge with a two-slot equality tensor to make the resulting graph bipartite. These steps preserve the count and give $O_k(n+m)$ wires with maximum degree at most $\max(k,3)$.

Take $s=n+m$, $p=n+1$, and $\ell=1$. Each satisfying assignment to the occurring variables contributes one. Multiply by $2^u$ for the $u$ unused variables. Since the total count is at most $2^n$, its residue modulo $2^{n+1}$ determines it exactly. At bounded clause density $m\le Dn$, the resulting time is $(n+m)^{O_{k,D}(1)}2^{O_{k,D}(n/\sqrt{\log n})}$. For arbitrary density, the paper uses a separate reduction to networks with $O_k(n\log\log n)$ wires and obtains time $(n+m)^{O_k(1)}2^{O_k(n\log\log n/\sqrt{\log n})}$. Both bounds use polynomial space. [Contraction theorem and SAT encodings in the paper](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex)

## 2. Spectral points and placements

### Spectral points, wire distances, and placements

**Definition (spectral point).** Fix a field $K$ and a finite set of sites $S$. For each shape $m:S\to\mathbb N$, let $X_m$ be its set of valid index tuples as in Section 1. Write $\mathcal T_S(K)$ for the set of all pairs $(m,T)$ where $m$ is such a shape and $T:X_m\to K$ is a coefficient function. In symbols, this is the disjoint union

$$
\mathcal T_S(K)=\bigsqcup_{m:S\to\mathbb N} K^{X_m}.
$$

A spectral point is a function $F:\mathcal T_S(K)\to\mathbb R_{\ge 0}$ satisfying the four axioms below. We abbreviate $F(m,T)$ to $F(T)$ when the shape is understood. Equivalently, $F$ gives one function on each fixed-shape space. The axioms relate those functions across shapes. For instance, knowing $F(A)$ and $F(B)$ determines $F(A\oplus B)$, whose dimension at each site is the sum of the corresponding dimensions of $A$ and $B$.

1. **Normalization.** Give every site dimension one, so the array has just one entry. For the arrays $\mathbf{0}$ and $\mathbf{1}$ with entry zero and one, respectively, $F(\mathbf{0})=0$ and $F(\mathbf{1})=1$.
2. **Monotonicity.** If $A\preceq B$, then $F(A)\le F(B)$.
3. **Multiplication.** $F(A\otimes B)=F(A)F(B)$.
4. **Addition.** $F(A\oplus B)=F(A)+F(B)$.

**Example.** With two sites, matrix rank over $K$ is a spectral point. Multiplying a matrix on the left and right cannot increase its rank. Ranks multiply under the Kronecker product and add under block diagonal sum. The same rank function accepts rectangular matrices of every shape over the fixed field. For instance, the two-by-two identity has value $2$.

**Definition (wire distance).** Fix a spectral point $F$ and let $W_{ij}$ be the binary wire from [Section 1](#binary-wires). Its **wire distance** in unit scale is $d_F(i,j)=\log_2 F(W_{ij})$, with $d_F(i,i)=0$ by definition. The logarithm is defined because projecting both ends onto their zero-index coordinates restricts the wire to $\mathbf{1}$. Monotonicity gives $F(W_{ij})\ge 1$. For the two-site rank example, the distance between the sites is $\log_2 2=1$.

**Definition (spectral placement).** A placement of a vertex set $V$ is a triple $(S,F,f)$ consisting of a finite site set $S$, a spectral point $F$ on $S$, and a function $f:V\to S$. This gives the vertex pair $u,v$ the distance $d(u,v)=d_F(f(u),f(v))$. Several vertices can occupy one site.

For a tensor network with node set $V$, this gives a placement of its nodes. Evaluating their distances requires only the node assignment and the spectral point. The local tensors and paired slots specify a separate operation, network contraction. In the ports hypothesis below, $V$ is the vertex set of a graph, and its edges specify which vertex pairs enter the edge energy. The definition also gives distances for pairs with no edge between them.

### The ports hypothesis

Let $G$ be a regular symmetric multigraph with vertex set $V$ of size $n$. In coordinates, $m_{uv}=m_{vu}$ is the number of directed arcs from $u$ to $v$. Regularity means that $\sum_v m_{uv}=k$ for every $u$, where $k>0$ is the degree. There are $nk$ arcs altogether.

For a placement with vertex distances $d$, define two averages.

$$
\mathrm{PairEnergy}(d)=\frac{1}{n^2}\sum_{u,v\in V}d(u,v)^2,
\qquad
\mathrm{EdgeEnergy}_G(d)=\frac{1}{nk}\sum_{u,v\in V}m_{uv}\,d(u,v)^2.
$$

The first samples two vertices independently and uniformly. The second samples a directed arc uniformly and uses its endpoints. Both sums are over ordered pairs.

**Definition.** The field $K$ **has ports** if there exist a degree bound $D\in\mathbb{N}$ and a constant $\gamma>0$ with the following property. For every $N\in\mathbb{N}$, there exists a regular symmetric multigraph $G$ with at least $\max(2,N)$ vertices and degree at most $D$ such that **every spectral placement** of its vertices over $K$ satisfies

$$
\mathrm{PairEnergy}(d)\le\gamma\,\mathrm{EdgeEnergy}_G(d).
$$

The graph may depend on $N$. Once chosen, it must satisfy the inequality for every choice of $S$, $F$, and $f$. The proposition that this holds for $K=\mathbb{F}_2$ is called `F2HasPorts` in Lean.

### Reading the code

| Definitions above | Lean declarations |
| --- | --- |
| Tensor coordinates, restriction, product, direct sum, binary wire | [Tensor.lean](SpectralPorts/Tensor.lean) |
| Spectral point, wire distance, placement | [Placement.lean](SpectralPorts/Placement.lean) |
| Regular multigraph, energies, ports | [Ports.lean](SpectralPorts/Ports.lean) |

The project currently states the hypothesis. With Elan installed, build from the repository root with `lake update`, `lake exe cache get`, and `lake build`, in that order.
