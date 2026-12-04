# Redrawing alternating vertices of a lifted interval

Choose an interval of a donor, translate it by one coordinate, and insert a step at each end. Fix either all the even-indexed or all the odd-indexed vertices in chronological order. Every remaining position may take any cube vertex. This includes positions arbitrarily far from the translated interval.

**Criterion.** For the lengths in this search, a completion exists exactly when the fixed sites are distinct, each consecutive pair of fixed sites has a common neighbour adjacent to precisely those two fixed sites, and each free endpoint has a neighbour of its fixed neighbour adjacent to no other fixed site. All fixed sites have the same cube parity. Two successive fixed sites must differ in two bits, so their only possible common neighbours are the two other corners of their square. Every free vertex has the opposite parity, and its required set of fixed neighbours uniquely identifies its position. Choices at distinct free positions can therefore neither coincide nor make a chord. Taking any allowed choice at every position proves sufficiency. The endpoint argument uses the fact that the first and last fixed sites are distinct.

| Source | Interval, coordinate and fixed parity choices | Successful choices |
|---|---:|---:|
| Eleven 96-edge eight-cube paths | 836,528 | 26 |
| All 1,042 archived 190-edge nine-cube paths | 343,910,016 | 0 |
| All 131 archived 191-edge nine-cube paths | 43,689,024 | 0 |

Four of the eleven eight-dimensional donors give a 98-edge construction. The saved example for each successful donor was checked for all unordered vertex pairs. The freedom to change nearly half the vertices is substantial, but the order and positions of the anchors remain prescribed. [Eight-cube witnesses](eight96-0-11.json) · [192-edge search](near190-0-1042.json) · [193-edge search](records-0-131.json)
