# Spectral ports

Does the two-element field have ports? This Lean 4 project is a reading companion to OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors*, especially the wire construction and Definition 11.1. Start with `F2HasPorts` to see the question, or start with `Tensor.wire` to see where the geometry comes from.

## Read the quantifiers

Choose a degree bound $D$ and an energy constant $γ>0$. For every minimum size $N$, find a regular symmetric multigraph $G$ of order at least $N$ and degree at most $D$. **After choosing the graph**, allow any spectral point on any finite set of sites and any assignment $f$ of vertices to those sites. The required inequality is

$$
\mathbb E_{u,v}\,d(f(u),f(v))^2
\leq \gamma\,\mathbb E_{u\to v}\,d(f(u),f(v))^2.
$$

On the left, sample two vertices independently and uniformly. On the right, sample a uniform directed arc, counting multiplicities. A common positive rescaling of the wire prices multiplies both sides by the same square, so the code uses unit scale.

## Follow one wire

1. [Tensor.lean](SpectralPorts/Tensor.lean) gives each site a basis. A tensor coefficient takes one index per site. For distinct endpoints $u,v$, the binary wire has coefficient one precisely when the two endpoint bits agree. Every other site has a single possible index.
2. [Placement.lean](SpectralPorts/Placement.lean) evaluates that tensor. A spectral point $F$ turns direct sums into sums, grouped tensor products into products, and local restrictions into inequalities. Its wire distance is $\log_2 F(W_{uv})$ for distinct endpoints. A placement then chooses a site for each graph vertex.
3. [Ports.lean](SpectralPorts/Ports.lean) defines both averages and states the field-level hypothesis. Open this module and inspect `#print SpectralPorts.HasPorts` to see which choices can depend on the graph.

## A four-site calculation

Split the sites as $\{0,1\}\mid\{2,3\}$. Flatten the wire tensor into a matrix with left indices as rows and right indices as columns. For the wire from 0 to 2, this is the two-by-two identity, of rank two. For the wire from 0 to 1, the matrix has one column with two nonzero entries, of rank one even over the two-element field. Taking base-two logarithms gives distances one and zero respectively. For a product of wires the flattenings multiply by Kronecker product up to row and column permutations, so the log-rank counts exactly the crossing wires.

## Working on the skeleton

With Elan installed, run `lake update`, `lake exe cache get`, and `lake build` in the repository root. The two intentional `sorry` declarations are `Tensor.product` and `Tensor.directSum`. A first exercise is to implement the grouped product by decoding each local index into a pair. The four-site calculation above is the first proposed example to formalize. `F2HasPorts` is a proposition for study and carries no proof.
