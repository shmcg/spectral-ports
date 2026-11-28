# Spectral ports over the two-element field

This Lean project develops the definitions behind the ports hypothesis in OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors* (Definition 11.1). The starting point is a matrix over the two-element field. The goal is to state an inequality about graphs.

## 1. Tensors, sites and wires

**Definition.** Let $K$ be a field. Let $S$ be a finite set whose elements are called *sites*. We label each $s \in S$ with dimension $m_s$ via a function $m: S \to \mathbb{N}$. Define the set of *valid index tuples* with respect to $S$ and $m$, denoted $X = X(S, m)$, by

$
X = \lbrace x:S\to\mathbb{N}\mid x(s) < m_s\text{ for every }s\in S\rbrace.
$

Write $x_s=x(s)$. A **tensor** with these dimensions and coefficients in $K$ is a function $T:X\to K$. 

**Example (a square matrix).** An $n\times n$ matrix over $K$ has two sites, row and column. Its dimension function assigns $n$ to each site, so its shape is $(n,n)$. Writing a valid tuple as $(i,j)$, the matrix is the function that sends $(i,j)$ to its entry in row $i$ and column $j$. The valid indices satisfy $0\le i<n$ and $0\le j<n$. For example, a $2\times 2$ matrix has indices 0 and 1 at each site. Counting from 0 through $n$ inclusive would give $n+1$ choices per site.

**Claim.** Fix the field $K$, the sites, and their dimensions, so that the set $X$ of valid tuples is fixed. The tensors of this shape form the vector space $K^X$ of all functions from $X$ to $K$, with pointwise addition and scalar multiplication.

**Proof.** By definition, a tensor of this shape is exactly a function $T:X\to K$. For tensors $T,U$ and a scalar $a\in K$, define

$$
(T+U)(x)=T(x)+U(x),\qquad (aT)(x)=a\,T(x).
$$

Both right-hand sides belong to $K$ for each $x\in X$, so these formulas again define tensors of the same shape. The zero tensor is the constant function $0_X(x)=0$, and the additive inverse of $T$ is the function $(-T)(x)=-T(x)$.

Two functions on $X$ are equal if their values agree at every $x\in X$. Thus we can check each vector-space axiom at a single arbitrary $x$. For example, distributivity follows from the field law in $K$:

$$
(a(T+U))(x)=a(T(x)+U(x))=aT(x)+aU(x)=(aT+aU)(x).
$$

The same pointwise check gives associativity and commutativity of addition, the zero and inverse laws, distributivity in the scalar argument, compatibility of scalar multiplication with multiplication in $K$, and the identity law $1T=T$. These are all the vector-space axioms. $\square$

**Claim (standard basis).** For each $x\in X$, define $E_x:X\to K$ by setting $E_x(y)=1$ if $y=x$ and $E_x(y)=0$ otherwise. The functions $E_x$ form a basis of $K^X$. Every tensor $T$ has the unique expansion

$$
T=\sum_{x\in X}T(x)E_x.
$$

**Proof.** Evaluate a linear combination with coefficients $a_x\in K$ at any $y\in X$. The only surviving term is the one indexed by $y$, so its value is $a_y$. Hence the combination equals $T$ exactly when $a_y=T(y)$ for every $y$. This proves existence and uniqueness. $\square$

For a matrix of dimensions 2 by 3, these are the six matrices with a single one. The coefficient of the basis matrix with its one in row $i$ and column $j$ is precisely the entry $T(i,j)$.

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

**Example (a wire on two sites).** Let the two sites be $u$ and $v$. Each has dimension two, so the wire has shape $(2,2)$. The row index is the bit at $u$, and the column index is the bit at $v$. Each cell gives the corresponding wire coefficient.

| Row at site u | Column 0 at site v | Column 1 at site v |
| --- | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 0 | 1 |

This is the two-by-two identity matrix. Its diagonal entries are one because the endpoint bits agree. Its standard basis expansion is

$$
W_{uv} = E_{(0,0)} + E_{(1,1)}.
$$

**Example. Joining two wires.** Put one binary wire between sites $a,b$ and another between $b,c$. Write $W(i,j)$ for the entry of the identity matrix at row $i$, column $j$. Together the wires have coefficient $W(i,j)W(k,\ell)$, where $a$ carries $i$, $b$ carries the pair $(j,k)$, and $c$ carries $\ell$. Thus the middle site has four possible indices, one for each pair of bits.

At $b$, keep the terms with $j=k$ and sum out that common bit. This sends a four-entry table $h$ at the middle site to the scalar $h(0,0)+h(1,1)$, a linear operation over the field. For fixed endpoint bits $i,\ell$, the new coefficient is

$$
\sum_{t=0}^1 W(i,t)W(t,\ell)=W(i,\ell).
$$

Indeed, when the endpoints agree, exactly one choice of $t$ contributes one. When they differ, neither choice contributes. The result is a wire from $a$ to $c$. The site assignment is what makes this a *local* operation: both indices being joined belong to $b$. Later this calculation will give the triangle inequality for wire distances.

### Worked examples over the two-element field

**One site of dimension three.** Let the site be $a$. A valid tuple is determined by the single integer $x(a)$, which can be 0, 1, or 2. Write $T(j)$ for the value of $T$ on the tuple with $x(a)=j$. Choosing $T(0)=1$, $T(1)=0$, and $T(2)=1$ gives the vector $(1,0,1)=E_0+E_2$. If $U=(0,1,1)$ on the same site, then $T+U=(1,1,0)$. The last coordinate vanishes because $1+1=0$ in $\mathbb{F}_2$.

**Two sites of different dimensions.** Let site $a$ have dimension two and site $b$ have dimension three. Write $(i,j)$ for the function $x$ with $x(a)=i$ and $x(b)=j$. Define $A$ to have value one on $(0,1)$ and $(1,2)$ and zero on the other four tuples. Using $i$ for the row and $j$ for the column gives

$$
A=\begin{pmatrix}0&1&0\\0&0&1\end{pmatrix}
  =E_{(0,1)}+E_{(1,2)}.
$$

For example, $A(1,2)=1$. The reversed pair $(2,1)$ is outside the domain because site $a$ only allows indices 0 and 1. The matrix has six entries, so its ambient vector space has dimension six. Over $\mathbb{F}_2$ there are $2^6$ possible tensors of this shape, one for each assignment of six bits.

**Three sites encoding a parity equation.** Let $a,b,c$ each have dimension two. Write their indices in that order as $(i,j,k)$. Define $P(i,j,k)=1$ when $i+j=k$ in $\mathbb{F}_2$, and set it to zero otherwise. To display all eight coefficients, fix $k$ and tabulate the remaining two indices as a matrix, with $i$ indexing rows and $j$ indexing columns.

$$
k=0:\quad \begin{pmatrix}1&0\\0&1\end{pmatrix}
\qquad
k=1:\quad \begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

For instance, $P(1,1,0)=1$ because $1+1=0$. Reading the ones from the two matrices gives the basis expansion

$$
P=E_{(0,0,0)}+E_{(1,1,0)}+E_{(0,1,1)}+E_{(1,0,1)}.
$$

Here $E_{(1,1,0)}$ corresponds to the product of the local basis vectors $e^{(a)}_1\otimes e^{(b)}_1\otimes e^{(c)}_0$. This product supplies one of the four terms in $P$.

### Three operations on tensors

In each definition the tensors have the same set of sites. Their local dimensions may differ.

**Restriction.** Write $A\preceq B$ if we can obtain $A$ from $B$ by applying one linear map at each site. For a two-site tensor this means $A=M B N^{\mathsf{T}}$ for some matrices $M,N$. In general, if $M_s$ is the matrix at site $s$, the condition is

$$
A(x)=\sum_y B(y)\prod_{s\in S} M_s(x_s,y_s).
$$

The sum runs over the index tuples of $B$. Each $M_s$ has one row for each new index at $s$ and one column for each old index. All arithmetic here takes place in $K$.

**Grouped tensor product.** In $A\otimes B$, each site receives a pair of indices $(x_s,y_s)$, one from each tensor. The coefficient at this tuple of pairs is $A(x)B(y)$. If the old dimensions at a site are $a$ and $b$, the new dimension is $ab$. For matrices this operation is the Kronecker product.

**Direct sum.** In $A\oplus B$, each site receives $a+b$ possible indices, divided into an $A$ block and a $B$ block. If every site chooses its $A$ block, use the corresponding coefficient of $A$. If every site chooses its $B$ block, use the coefficient of $B$. A mixed choice gives zero. For matrices this is the block diagonal matrix with blocks $A$ and $B$.

## 2. Spectral points and placements

### Spectral points

Fix the sites $S$. A **spectral point** $F$ assigns a nonnegative real number $F(T)$ to each tensor on $S$, over all choices of local dimensions. It satisfies the following axioms.

1. **Normalization.** Give every site dimension one, so the array has just one entry. For the arrays $\mathbf{0}$ and $\mathbf{1}$ with entry zero and one, respectively, $F(\mathbf{0})=0$ and $F(\mathbf{1})=1$.
2. **Monotonicity.** If $A\preceq B$, then $F(A)\le F(B)$.
3. **Multiplication.** $F(A\otimes B)=F(A)F(B)$.
4. **Addition.** $F(A\oplus B)=F(A)+F(B)$.

**Example.** With two sites, matrix rank over $K$ is a spectral point. Multiplying a matrix on the left and right cannot increase its rank. Ranks multiply under the Kronecker product and add under block diagonal sum. Although the matrix entries are bits, its rank is an ordinary integer. For instance, the two-by-two identity has value $2$.

### Wire distances and spectral placements

Fix a spectral point $F$ and let $W_{ij}$ be the binary wire from [Section 1](#binary-wires). Its **wire distance** in unit scale is $d_F(i,j)=\log_2 F(W_{ij})$, with $d_F(i,i)=0$ by definition. The logarithm is defined because projecting both ends onto their zero-index coordinates restricts the wire to $\mathbf{1}$. Monotonicity gives $F(W_{ij})\ge 1$. For the two-site rank example, the distance between the sites is $\log_2 2=1$.

Given a vertex set $V$, a **spectral placement** consists of a finite site set $S$, a spectral point $F$ on $S$, and a function $f:V\to S$. This gives the vertex pair $u,v$ the distance $d(u,v)=d_F(f(u),f(v))$. Several vertices can occupy one site.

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

The project currently states the hypothesis. The definitions of `Tensor.product` and `Tensor.directSum` have `sorry` bodies. With Elan installed, build from the repository root with `lake update`, `lake exe cache get`, and `lake build`, in that order.
