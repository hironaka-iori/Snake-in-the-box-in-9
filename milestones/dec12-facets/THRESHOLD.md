# The 112-vertex threshold in the eight-cube

**Theorem.** The maximum number of vertices in an induced linear forest of $Q_8$ with at most 13 components is exactly 112. This yields **$a(9)\le223$**, with length measured in edges. The upper bound is computer-assisted.

## Why it bounds every nine-cube snake

Suppose a snake has at least 224 edges. Its first 224 edges form an induced path with 225 vertices. Some coordinate changes at most $\lfloor224/9\rfloor=24$ times. Cutting on that coordinate partitions the path into at most 25 alternating runs. In either eight-face there are at most 13 runs, each an induced path, with no adjacency between distinct runs. The more populated face has at least 113 vertices. Trim leaves or isolated vertices until exactly 113 remain. Neither operation increases the number of components.

We exclude all such forests of order 113 below. The reduction puts no restrictions on the endpoints, the distribution of coordinate changes, or the shape of a snake.

## A sharp example for the forest problem

Use the [product construction in Section 7 of *New Snake-in-the-Box Records via Snakepit Surgery and Learned Construction*](https://arxiv.org/html/2607.15270v3#S7). These two 13-edge paths in the five-cube are disjoint.

~~~text
 0  1  3  7 15 14 10 26 27 25 29 21 20 22
31 30 28 24  8  9 13  5  4  6  2 18 19 17
~~~

Identify $Q_8=Q_5\times Q_3$. At each even-parity address of $Q_3$ place the first path, and at each odd address place the second. Within a five-face, two entries differ by one bit exactly when consecutive. Adjacent five-faces use disjoint five-bit labels. Thus there are eight components on 14 vertices each, for 112 vertices and 104 edges. This gives the same maximum order of 112 for every component limit from 8 to 13. At that order the [104-edge maximisers](../dec12-global/SHARP8.md) form 1,173 classes.

## Reducing 113 vertices to seven-cube tests

Let $E$ be the number of edges of the proposed forest, so $100\le E\le112$. Choose a coordinate with the fewest edges, say $t$. Its two seven-faces have occupied sets $A,B$ and induced edge counts $e_A,e_B$. Then

$$
t\le14,\qquad e_A+e_B=E-t\ge\lceil7E/8\rceil\ge88.
$$

Orient the cut by taking the side with greater $3e+16|V|$ as $A$, breaking ties arbitrarily. With $n=|A|$ this gives

$$
3(e_A-e_B)\ge16(113-2n).
$$

The largest possible order of a seven-face is 64 by the four-cube test. If $n\le54$, the two inequalities force $e_A\ge58$, exceeding $n-1$. For $n=55$ they require $e_A\ge52$, whereas the [seven-cube classification](../dec12-global/README.md) gives at most 51. The remaining coverage is as follows.

| $n$ | $113-n$ | Lower bound for $e_A$ | Upper bound used for $e_B$ | Replay |
|---:|---:|---:|---:|---|
|56|57|47|$e_A-6$|[Weighted split](../dec12-global/README.md#the-weighted-56--57-split-of-the-eight-cube)|
|57|56|42|$e_A+5$|[Seven-face search](sharp.cpp)|
|58|55|37|51|[Seven-face search](sharp.cpp)|
|59|54|35|53|[Seven-face search](sharp.cpp)|
|60–64|53–49|none|$112-n$|[Seven-face search](sharp.cpp)|

For instance $n=56$ gives $e_A-e_B\ge6$ by integrality. In the opposite orientation $n=57$ it gives $e_A-e_B\ge-5$. For $n=58$ the 51-edge bound on the opposite side gives $e_A\ge37$. At $n\ge59$ acyclicity suffices for the partner bound.

## Checking the opposite side

The [cover and crossing searches](SHARP.md#reducing-the-number-of-covers) apply verbatim with $N=113$, $C=13$ and the bounds from the table. A crossing set $X=A\cap B$ is independent, since adjacent crossings create a square. Each member has room for at most one horizontal edge in each face. Each cover sent to the second search is reconsidered from the full set $A$. The node limit in the first search has no effect on completeness.

There is one additional [exact test](exact.hpp). Once degree constraints hold, the provisional opposite face consists of fixed sites $X\cup W$ and a set $R'$ of optional sites. If $b$ further deletions are needed, enumerate every $b$-subset of $R'$ in increasing index order. Deletion cannot increase any directional edge count or the total. Each deleted vertex loses at most two edges, so a current count more than $2b$ above the partner bound is impossible. At the required cardinality check the forest identity by a simultaneous flood fill in the two layers,

$$
c(A\cup B)=113-e_A-e_B-t,
$$

where the union denotes the two layers with their crossing edges. For a graph on 113 vertices this identity is equivalent to acyclicity. A single survivor would prevent the exclusion.

## Replay and counts

Run both commands from this directory with a C++20 compiler supporting unsigned 128-bit integers.

~~~sh
g++ -O3 -std=c++20 -march=native ../dec12-global/profiles.cpp -o profiles
./profiles
g++ -O3 -std=c++20 -march=native sharp.cpp -o sharp
./sharp 113
~~~

The first executable checks the seven-cube bounds and the weighted 56-site case. It finds 88,588 classes at order 56 with at least 47 edges and tests 947,802,003 crossing sets, leaving none unresolved. The other orientations have these counts. Rows include repeated representatives arising from the choice of a largest six-face.

| $n$ | Masks | Cover nodes | Second searches | Crossing sets | Exact nodes | Survivors |
|---:|---:|---:|---:|---:|---:|---:|
|57|13,855,814|4,868,397,411|5,678|10,067,862,894|177|0|
|58|97,598,145|2,713,584,749|410|3,870,973,412|0|0|
|59|16,081,488|58,054,318|0|0|0|0|
|60|6,123,056|192,318|0|0|0|0|
|61|705,273|174|0|0|0|0|
|62|66,604|7|0|0|0|0|
|63|4,288|0|0|0|0|0|
|64|134|0|0|0|0|0|

The second executable accepts optional inclusive ranges. For example `./sharp 113 57 57 1 222` and `./sharp 113 57 57 223 2161` partition the 57-site row. The first two range arguments select the order, and the last two select the one-based index of the marked six-face. All searches run in memory.
