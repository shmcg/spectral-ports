# Spectral ports

Can the edges of a sparse graph tell us how far apart its vertices are on average? For an expander, we know one sense in which the answer is yes. Color half its vertices red and half blue. Two independent random vertices have different colors with probability $1/2$. Expansion guarantees that a random edge also sees different colors with probability bounded below by a constant.

The **ports hypothesis over $\mathbb F_2$** asks for graphs that pass a larger collection of tests. In each test we assign vertices to sites, and a rule from tensor algebra gives a distance between sites. The red–blue test is one example. This Lean 4 project develops the definitions needed to state the hypothesis in OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors* (Definition 11.1).

## How can a tensor give two sites a distance?

Take four sites named $a,b,c,d$. A *site* labels one factor of a tensor product. Put one bit at $a$ and one at $c$, and give each unused site a one-dimensional factor. The **wire** $W_{ac}$ is the equality table for those bits. Its coefficient is 1 on inputs 00 and 11, and 0 on 01 and 10. The coefficients belong to $\mathbb F_2$.

Here is one way to assign this tensor a number. Color $a,b$ red and $c,d$ blue. Arrange the tensor as a matrix, using the red indices for the rows and the blue indices for the columns. Take its rank over $\mathbb F_2$. Call this rule $F$.

| Wire | Matrix across the red–blue cut | $F(W)$ | Distance $\log_2 F(W)$ |
| --- | --- | ---: | ---: |
| $W_{ac}$ | The row is the bit at $a$ and the column is the bit at $c$. Equality gives the two-by-two identity. | 2 | 1 |
| $W_{ab}$ | Both bits index the rows. The only column has entries $(1,0,0,1)$ in bit-string order. | 1 | 0 |

That last column recovers the red–blue test. Distinct sites can have distance zero. For several independent wires, the matrix ranks multiply, so the logarithm counts the wires crossing the cut.

## What makes a rule a spectral point?

Fix the sites. A **spectral point** $F$ assigns a nonnegative real number to every tensor on those sites, allowing arbitrary local dimensions. Cut rank is one such rule. The axioms explain which other rules the hypothesis tests.

- The zero tensor has value 0 and the scalar unit has value 1.
- If one linear map at each site transforms $B$ into $A$, then $F(A)\le F(B)$. In Lean the target comes first in `Tensor.Restricts A B`.
- Putting two tensors in disjoint blocks at every site adds their values. Taking their tensor product and grouping factors at each site multiplies their values.

One choice of $F$ now sets **all** the distances at once. For distinct sites $i,j$, set $d_F(i,j)=\log_2 F(W_{ij})$, and set $d_F(i,i)=0$. To see why a triangle inequality enters, put wires on $i,j$ and $j,k$. At the middle site, apply the linear functional that tests whether its two bits agree. The resulting tensor is the wire on $i,k$. Restriction monotonicity and multiplication give $F(W_{ik})\le F(W_{ij})F(W_{jk})$. Taking logs gives the triangle inequality for three distinct sites.

## What must a port graph do?

A **placement** chooses the sites, a spectral point $F$, and a map $f$ sending every graph vertex to a site. Several vertices may occupy the same site. The graph supplies the pairs to sample. The placement supplies the distances to measure.

| Quantity | Experiment |
| --- | --- |
| Pair energy | Pick two vertices independently and uniformly. Measure the squared distance between their sites and take the average. |
| Edge energy | Pick a uniform directed edge, counting multiplicities. Measure the same squared distance between its endpoints’ sites and take the average. |

**The field has ports** if there are constants $D$ and $\gamma>0$ such that for every minimum size $N$ one can choose a regular symmetric multigraph on at least $\max(2,N)$ vertices, of degree at most $D$, satisfying

$$
\text{pair energy} \;\le\; \gamma\,\text{edge energy}
$$

for **every placement** over the field. The graph can depend on $N$. The same graph must work as the sites, spectral point, and vertex assignment vary. In the balanced red–blue example, squared distance is simply the indicator of different colors, so the inequality requires at least a $1/(2\gamma)$ fraction of the edges to cross.

## Reading the Lean skeleton

| File | Declarations to inspect |
| --- | --- |
| [Tensor.lean](SpectralPorts/Tensor.lean) | `Tensor.coeff` is the coefficient table. `Tensor.wire` constructs the equality table. |
| [Placement.lean](SpectralPorts/Placement.lean) | `SpectralPoint.value` evaluates a tensor. `wireDistance` takes its log on a wire. `Placement.site` assigns a vertex to a site. |
| [Ports.lean](SpectralPorts/Ports.lean) | `pairEnergy` and `edgeEnergy` implement the sampling averages. `F2HasPorts` specializes `HasPorts` to `ZMod 2`. |

The repository states the hypothesis. The grouped product and direct sum still have `sorry` bodies. The cut-rank example and triangle argument above are exercises to formalize.

To build with Elan installed, run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
```
