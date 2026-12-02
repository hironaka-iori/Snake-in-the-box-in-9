# The shortest single snake visiting prescribed components

Let $F$ be an induced linear forest in a coordinate face $Q_d$, consisting of $r\ge2$ path components. In a cube with at least $r$ further coordinates, there is an exact formula for the shortest snake meeting that face in precisely $F$. For endpoints $u,v$ of different components define

$$
c(u,v)=\min\bigl\{2+\operatorname{dist}_{Q_d-(F\setminus\{u,v\})}(u,v),
                      4+d_{\mathrm H}(u,v)\bigr\}.
$$

An unavailable route in the first term has infinite distance. Order and orient the components. Add $c(u,v)$ between the exit of each component and the entrance of the next. The minimum of this sum over orders and orientations, plus the original edges of $F$, is the required length.

**Lower bound.** All edges of each component must occur consecutively in the final induced path. Between two components the snake leaves the face. If it stays at exterior Hamming weight one until returning, its nonzero exterior coordinate is fixed. In that layer it must avoid every selected vertex of $F$ beneath it except the entrance and exit, since otherwise it would introduce a chord. If the excursion reaches exterior weight two, it uses at least four exterior moves and at least the Hamming distance in base coordinates.

**Construction.** Assign a different exterior coordinate to each of the $r-1$ excursions and reserve one further coordinate. For the first term, rise one step, follow a shortest path in the indicated graph, then descend. For the second, rise in the assigned direction and the reserved direction, follow any base geodesic at height two, and descend in reverse order. Distinct excursions have their own exterior directions, so their outside vertices differ in at least two coordinates. A vertex at height two has no neighbour in the original face. At height one, the only contacts with $F$ are the prescribed boundary edges. Shortest paths are induced, and different components of $F$ have no mutual edges. This proves attainment. If a minimising order uses only the first alternative, $r-1$ exterior coordinates suffice.

For the saturated five-face containing two seven-vertex runs and two singletons, the minimum is **25 edges** in every dimension from eight onwards. All 96 oriented orders were evaluated. There is also a direct lower bound. The four components contribute twelve edges. Each of the three excursions needs two exterior steps and connects non-neighbouring face vertices. Two components have even endpoints and two have odd endpoints. At least one excursion consequently needs at least three base steps; the other two each need at least two. The resulting bound $12+6+3+2+2=25$ is attained using only three exterior axes. [Shortest path and all order counts](shortest.json) · [Independent 165-edge extension of the same face type](../theory/profiles/missing/snake-165.json)
