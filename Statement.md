# A descent at order 46

Write T(r,n) for the set of all natural numbers m such that every simple graph on
Fin n with at least m edges and chromatic number at least r contains a triangle.
The notation in Lean is `Erdos1011.thresholds r n`. No minimum is built into
this definition. For example, 0 belongs if the triangle-free class is empty.
An independent set has no adjacent pair. All graphs below are finite and simple.

## Statements

1. Let G be triangle-free and require at least five colours. Choose disjoint
   independent sets P,Q with maximum total size. Put R = V ∖ (P ∪ Q),
   s = |R|. If s ≥ 8, the number of edges with at least one endpoint outside R
   is at most |P||Q| + s(s−4) − 1. No maximality of G or distinctness of
   neighbourhoods is required.
2. At order 46, if every independent set has size at most 19, such a graph
   has at most 405 edges.
3. If 426 ∈ T(5,47), then 406 ∈ T(5,46).
4. Every m ∈ T(5,46) is at least 406. In particular,
   if 426 ∈ T(5,47), then IsLeast (T(5,46)) 406.

The external mathematical input for applying statement 4 is **only**
426 ∈ T(5,47). This is the upper half at n = 47 of the five-colour theorem
of Agrawal and collaborators, Lean declaration `Erdos1011.Five.exact_ge47`
in `prabhavag/erdos-1011-five-colour`, revision
`6cb08e892d89f24cc06ef20e1d5664482f6b8277`.
The supplied local Lean proof treats this membership as an explicit hypothesis.
It does not import the external proof. In particular no claim here relies on
the value of an answer placeholder in a conjecture file.

## Proof

Write N(x) for the neighbours of x and D(x)=N(x)∩R for its label. Each label
is independent. If xy is an edge, its two labels are disjoint. R cannot be
the union of two independent sets, since P,Q use just two further colours.
Consequently |D(x)|+|D(y)| ≤ s−1 for an edge xy. Every independent subset I
of R has size at most s−3. Otherwise R∖I is independent or consists of two
adjacent vertices x,y. In the latter case use the two independent sets
{x} ∪ (I∖N(x)) and {y} ∪ (I∩N(x)), by triangle-freeness.

For a side P let H_P(I) consist of its vertices with a neighbour in I.
Every independent I ⊆ R satisfies |H_P(I)| ≥ |I|. Replacing H_P(I) by I
proves this by maximality. Q has the same property. Call this property expansion.

**Thinning.** On either side there is an expanding subset Y of size at most s.
Choose one of minimum size. For each y ∈ Y some independent I has
|H_Y(I)| = |I| and y ∈ H_Y(I), since deleting y breaks expansion. If a set U
has |H_Y(U)| ≤ |U|, the same inequality holds for U ∪ I. Indeed H_Y
preserves unions, H_Y(U) ∩ H_Y(I) contains H_Y(U ∩ I), and U ∩ I is
independent. Start with the empty set and adjoin one such I for each y. The
resulting union U ⊆ R has H_Y(U)=Y. This argument uses no matching theorem.

**Pricing the cross edges.** Take an expanding Y ⊆ Q of size at most s
and any X ⊆ P. Let C count the edges outside the induced graph on R.
Subtract |P||Q| from C. The difference is the sum of all label sizes on
P and Q minus the number of absent P,Q pairs. Deleting Q∖Y from this
expression can only increase it, since each deleted vertex y misses at least
|D(y)| vertices of P by expansion on its independent label and triangle-freeness.
Then delete P∖X by expansion of Y. Thus

    C − |P||Q| ≤ Σ_{x∈X}|D(x)| + Σ_{y∈Y} (|D(y)| + |N(y)∩X| − |X|).

No assertion about the chromatic number after deletion is needed. If all rows
in X have size t and k=|X|, a column y contributes at most s−1−t when
adjacent to a selected row, and exactly |D(y)|−k otherwise.

Let a,b count vertices with label size s−3 on P,Q respectively. Exchange the
sides if necessary so a ≥ b. The following cases cover every label size.

* If a ≥ s−5, take k=s−5 rows of size s−3. Each column contributes at
  most two. The total is at most (s−5)(s−3)+2s ≤ s(s−4)−1 for s ≥ 8.
* If 1 ≤ a ≤ s−6, take all a such rows. Each column contributes at most
  s−4−a ≥ 2, except that at most b columns can add one more. The total
  is at most a(s−3)+s(s−4−a)+b ≤ s(s−4)−2a.
* If a=0, both sides have maximum label size at most s−4. If P contains
  a row of size s−4, select that row alone. Each column contributes at
  most s−5 ≥ 3. The total is at most s−4+s(s−5). Otherwise thin P in
  place of Q and select no rows on Q, for a bound of s(s−5).

**Degree sums.** For any graph on v vertices with every edge degree sum at
most m, let D be the sum of degrees. Summing the endpoint degrees over edges
gives Σ d² ≤ mD/2. For each integer k ≥ 0, (d−k)(d−k−1) ≥ 0. Hence

    (4k+2−m)D ≤ 2v k(k+1).

At order 46 assume every independent set has size at most 19, so s ≥ 8.
For any edge the two full neighbourhoods are disjoint independent sets, so
m = 46−s is valid. For s ≥ 11 take m=35, k=17. This forces D < 812.
For s=8,9,10 apply the inequality inside R with m=s−1, using the
non-cover property of the two residual neighbourhoods. The table gives
integer upper bounds. The last column is twice the first two bounds added
to the residual degree bound.

| s | Product bound | surplus bound | k | residual D | total D |
|---|---:|---:|---:|---:|---:|
| 8 | 361 | 31 | 3 | 27 | 811 |
| 9 | 342 | 44 | 4 | 36 | 808 |
| 10 | 324 | 59 | 4 | 44 | 810 |

Here |P||Q| ≤ floor((46−s)²/4). Thus 406 edges are impossible under
the independence hypothesis. In the other case add one vertex adjacent
exactly to an independent set of at least 20 vertices. This preserves
triangle-freeness and cannot decrease chromatic number. A graph with at
least 406 edges would yield one with at least 426 on 47 vertices. This
proves the implication.

**Sharpness.** Start with K₂. At each step retain the old edges, add one
shadow of each vertex adjacent to its old neighbours, and add an apex
adjacent to all shadows. This preserves triangle-freeness by projection
away from the apex, since the shadows are independent. If a colouring uses
k+1 colours, remove the apex colour from the old vertices by replacing it
with the colour of the corresponding shadow. Old vertices with the apex
colour form an independent set, so this gives a k-colouring of the old
graph. Three steps yield 23 vertices and 71 edges, with at least five
colours required. The last apex (22) and the shadow (21) of the previous
apex have degrees 11 and 6 and are adjacent. Add 14 copies of 22 and 9
copies of 21. Make two vertices adjacent precisely when their originals are.
The graph contains its original and projects to it. Its edge count is
71+14·11+9·6+14·9 = 405. This is the known double Mycielski construction
from a pentagon used by Kitamura and Agrawal. It excludes every m ≤ 405
from T(5,46).
