# Spectral ports over the two-element field

This Lean project develops the definitions behind the ports hypothesis in OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors* (Definition 11.1). The starting point is a matrix over the two-element field. The goal is to state an inequality about graphs.

## 1. Tensors in coordinates

Write $K=\mathbb F_2=\{0,1\}$ for the field with addition and multiplication modulo two. In particular, $1+1=0$. The vector space $K^m$ consists of columns of $m$ elements of $K$. Its standard basis vectors $e_0,\ldots,e_{m-1}$ each have a single entry equal to one.

A **site** is a label for one vector space. Fix a finite set $S$ of sites and choose a dimension $m_s$ at each site $s$. In the standard bases, a **tensor** $T$ is an array with one index per site. For each tuple $x=(x_s)_{s\in S}$ with $0\le x_s<m_s$, the array has a coefficient $T(x)\in K$.

With one site this is a vector. With two sites of dimensions $m$ and $n$ it is an $m\times n$ matrix. The notation $e_i\otimes e_j$ denotes the matrix with a single one at position $(i,j)$. In general, $\bigotimes_{s\in S}K^{m_s}$ denotes the vector space of these arrays, with addition coefficient by coefficient.

## 2. Three operations on tensors

In each definition the tensors have the same set of sites. Their local dimensions may differ.

**Restriction.** Write $A\preceq B$ if we can obtain $A$ from $B$ by applying one linear map at each site. For a two-site tensor this means $A=M B N^{\mathsf T}$ for some matrices $M,N$. In general, if $M_s$ is the matrix at site $s$, the condition is

$$
A(x)=\sum_y B(y)\prod_{s\in S} M_s(x_s,y_s).
$$

The sum runs over the index tuples of $B$. Each $M_s$ has one row for each new index at $s$ and one column for each old index. All arithmetic here takes place in $K$.

**Grouped tensor product.** In $A\otimes B$, each site receives a pair of indices $(x_s,y_s)$, one from each tensor. The coefficient at this tuple of pairs is $A(x)B(y)$. If the old dimensions at a site are $a$ and $b$, the new dimension is $ab$. For matrices this operation is the Kronecker product.

**Direct sum.** In $A\oplus B$, each site receives $a+b$ possible indices, divided into an $A$ block and a $B$ block. If every site chooses its $A$ block, use the corresponding coefficient of $A$. If every site chooses its $B$ block, use the coefficient of $B$. A mixed choice gives zero. For matrices this is the block diagonal matrix with blocks $A$ and $B$.

## 3. Spectral points

Fix the sites $S$. A **spectral point** $F$ assigns a nonnegative real number $F(T)$ to each tensor on $S$, over all choices of local dimensions. It satisfies the following axioms.

1. **Normalization.** Give every site dimension one, so the array has just one entry. For the arrays $\mathbf 0$ and $\mathbf 1$ with entry zero and one, respectively, $F(\mathbf 0)=0$ and $F(\mathbf 1)=1$.
2. **Monotonicity.** If $A\preceq B$, then $F(A)\le F(B)$.
3. **Multiplication.** $F(A\otimes B)=F(A)F(B)$.
4. **Addition.** $F(A\oplus B)=F(A)+F(B)$.

**Example.** With two sites, matrix rank over $K$ is a spectral point. Multiplying a matrix on the left and right cannot increase its rank. Ranks multiply under the Kronecker product and add under block diagonal sum. Although the matrix entries are bits, its rank is an ordinary integer. For instance, the two-by-two identity has value $2$.

## 4. Wires, distances, and placements

For distinct sites $i,j$, the **binary wire** $W_{ij}$ gives dimension two to $i$ and $j$ and dimension one to every other site. Suppressing the one-dimensional factors, its tensor is

$$
W_{ij}=e_0\otimes e_0+e_1\otimes e_1.
$$

Its coefficient is one precisely when the endpoint indices agree. Thus its two-site matrix is the identity from the example above.

A spectral point assigns the wire the value $F(W_{ij})$. Its **wire distance** in unit scale is $d_F(i,j)=\log_2 F(W_{ij})$, with $d_F(i,i)=0$ by definition. The logarithm is defined because projecting both ends onto their zero-index coordinates restricts the wire to $\mathbf 1$. Monotonicity gives $F(W_{ij})\ge 1$. For the two-site rank example, the distance between the sites is $\log_2 2=1$.

Given a vertex set $V$, a **spectral placement** consists of a finite site set $S$, a spectral point $F$ on $S$, and a function $f:V\to S$. This gives the vertex pair $u,v$ the distance $d(u,v)=d_F(f(u),f(v))$. Several vertices can occupy one site.

## 5. The ports hypothesis

Let $G$ be a regular symmetric multigraph with vertex set $V$ of size $n$. In coordinates, $m_{uv}=m_{vu}$ is the number of directed arcs from $u$ to $v$. Regularity means that $\sum_v m_{uv}=k$ for every $u$, where $k>0$ is the degree. There are $nk$ arcs altogether.

For a placement with vertex distances $d$, define two averages.

$$
\mathrm{PairEnergy}(d)=\frac{1}{n^2}\sum_{u,v\in V}d(u,v)^2,
\qquad
\mathrm{EdgeEnergy}_G(d)=\frac{1}{nk}\sum_{u,v\in V}m_{uv}\,d(u,v)^2.
$$

The first samples two vertices independently and uniformly. The second samples a directed arc uniformly and uses its endpoints. Both sums are over ordered pairs.

**Definition.** The field $K$ **has ports** if there exist a degree bound $D\in\mathbb N$ and a constant $\gamma>0$ with the following property. For every $N\in\mathbb N$, there exists a regular symmetric multigraph $G$ with at least $\max(2,N)$ vertices and degree at most $D$ such that **every spectral placement** of its vertices over $K$ satisfies

$$
\mathrm{PairEnergy}(d)\le\gamma\,\mathrm{EdgeEnergy}_G(d).
$$

The graph may depend on $N$. Once chosen, it must satisfy the inequality for every choice of $S$, $F$, and $f$. The proposition that this holds for $K=\mathbb F_2$ is called `F2HasPorts` in Lean.

## Reading the code

| Definitions above | Lean declarations |
| --- | --- |
| Tensor coordinates, restriction, product, direct sum, binary wire | [Tensor.lean](SpectralPorts/Tensor.lean) |
| Spectral point, wire distance, placement | [Placement.lean](SpectralPorts/Placement.lean) |
| Regular multigraph, energies, ports | [Ports.lean](SpectralPorts/Ports.lean) |

The project currently states the hypothesis. The definitions of `Tensor.product` and `Tensor.directSum` have `sorry` bodies. With Elan installed, build from the repository root with `lake update`, `lake exe cache get`, and `lake build`, in that order.
