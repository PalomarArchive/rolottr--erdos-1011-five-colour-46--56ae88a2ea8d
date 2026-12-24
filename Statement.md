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
   neighbourhoods is required. The Lean theorem `Five.surplus` is stated for
   arbitrary vertex sets P, Q, R through `Cost G P Q R = cut G P Q + cut G P R
   + cut G Q R`, the sum of the adjacency counts from P to Q, from P to R and
   from Q to R; for the P, Q, R chosen here that sum is the number of edges
   with an endpoint outside R.
2. At order 46, if every independent set has size at most 19, such a graph
   has at most 405 edges.
3. At order 47, if s ≥ 8, such a graph has at most 424 edges.
4. If 426 ∈ T(5,47), then 406 ∈ T(5,46).
5. Every m ∈ T(5,46) is at least 406.
6. 426 ∈ T(5,47).
7. 406 is the least element of T(5,46). In particular the conditional
   statement 426 ∈ T(5,47) → IsLeast (T(5,46)) 406 follows.

Statement 6 is not proved in this repository and is not one of the theorems
compared for the registry. It is the order-47 theorem of Prabhav Agrawal,
imported from `prabhavag/erdos-1011-five-colour` revision
`0eb5c08ac5909a32636510b4889da15cab99e0dc` (Palomar Registry
`PALOMAR-2026-11-28-000008`): the Lean declaration `Erdos1011.Five.exact_ge47`
in `From47.lean` states that for every n ≥ 47 the least threshold is
⌊(n−6)²/4⌋+6. Statement 6 is its instance at n = 47, where ⌊41²/4⌋+6 = 426,
stated in `Five/Bridge.lean` as the membership `Five.at47_thm` and nothing
more. The package is used unmodified and pinned; `Five/Pin.lean` imports the
same constant `Erdos1011.thresholds` from it, so the instance is a membership
in the very set the other statements speak about, checked by the Lean kernel.

Statements 1–5 and 7 are proved here, as is the conditional form of statement 7
that versions 0.1.0 and 0.2.0 called the exact threshold: 426 ∈ T(5,47) →
IsLeast (T(5,46)) 406, the theorem `Five.exact46_of_at47`, which is statement
4 together with statement 5 and needs nothing from statement 6. Statement 7
itself follows from 4, 5 and 6 and is the only compared statement that uses the
imported theorem.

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

This proves statement 1.

**Degree sums.** For any graph on v vertices with every edge degree sum at
most m, let D be the sum of degrees. Summing the endpoint degrees over edges
gives Σ d² ≤ mD/2. For each integer k ≥ 0, (d−k)(d−k−1) ≥ 0. Hence

    (4k+2−m)D ≤ 2v k(k+1).

For any edge xy the two full neighbourhoods are disjoint independent sets, so
d(x)+d(y) ≤ |P|+|Q|. Inside R the label bound gives m = s−1.

At order 46 assume every independent set has size at most 19, so s ≥ 8.
For s ≥ 11 take m=35, k=17. This forces D < 812.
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
the independence hypothesis. This proves statement 2.

**Sides at order 47.** The same two bounds at order 47, with no hypothesis on
the independence number beyond s ≥ 8. For s ≥ 11 take m=36, k=17: the
inequality reads 34·D ≤ 2·47·17·18 = 28764, so D ≤ 846. For s = 8, 9, 10:

| s | Product bound | surplus bound | k | residual D | total D |
|---|---:|---:|---:|---:|---:|
| 8 | 380 | 31 | 3 | 27 | 849 |
| 9 | 361 | 44 | 4 | 36 | 846 |
| 10 | 342 | 59 | 4 | 44 | 846 |

So D ≤ 849 and the graph has at most 424 edges. This proves statement 3.

**One-step descent.** If G on `Fin 46` has an independent set A of size
≥ 20, adjoining a new vertex adjacent exactly to A yields a 47-vertex
triangle-free graph with chromatic number ≥ 5 and at least |E(G)| + 20 edges.
Thus |E(G)| ≥ 406 produces ≥ 426 edges at order 47, contradicting 426 ∈ T(5,47).
Together with statement 2 this proves statement 4.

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
71+14·11+9·6+14·9 = 405. It excludes every m ≤ 405 from T(5,46).
This proves statement 5.

Statement 7 is statement 4 with statement 6, together with statement 5.

The values of f_5 at orders 25 to 45 are not addressed here. Orders 25 to 43
remain open; orders 44 and 45 are claimed by a record of 24 December 2026
(H. Kim, Zenodo 10.5281/zenodo.25587089) that states that the order-46 case
was recorded earlier by the author of this repository. That record was not
checked in the preparation of this text.

## Why the order-47 bound is a premise

The descent cannot run at order 47. Adjoining a vertex to an independent set
of size ≥ 20 turns an order-48 bound U into an order-47 bound U−21, and
T(5,48) = ⌊42²/4⌋+6 = 447 gives at most 426 edges, one more than the 425 that
must be excluded. In general the join gives the bound T(5,n+1)−21 at order
n, which is below T(5,n) exactly for n ≤ 46, since T(5,n+1)−T(5,n) = ⌊(n−5)/2⌋
exceeds 20 first at n = 47.

Statement 3 does not close the gap either. The 425-edge graph at order 47 is
the same construction with 15 copies of the apex and 9 copies of the shadow.
Its twenty shadow vertices form an independent set P, and the neighbourhood of
a copy of the shadow, sixteen apex copies and the five second-step shadows,
forms an independent set Q of 21 vertices disjoint from it. The two are the
neighbourhoods of an edge of degree sum 41. They leave six vertices: the
5-cycle and one isolated vertex. So this graph has s = 6, below the eight that
statement 1 needs, and the degree-sum inequality alone leaves room for 470
edges there: for s ≤ 7 every edge has degree sum at most 40, and k = 20 gives
42·D ≤ 2·47·20·21 = 39480, that is D ≤ 940. A self-contained proof of
statement 6 has to handle residuals of at most seven vertices containing an
odd cycle; that is the part supplied by the imported theorem.
