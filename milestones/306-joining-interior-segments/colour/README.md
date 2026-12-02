# Constructing a snake by assigning four colours to a projected walk

Choose three cube coordinates and retain the other $n-3$. A proposed snake with $L$ edges gives a sequence $b_0,\ldots,b_L$ in the smaller cube. Each successive pair is equal or adjacent. Equal consecutive sites remain in the sequence. The three omitted bits are to be chosen freely at **every** position. The criterion applies to any such sequence, including one specified without a donor.

The eight corners of the omitted three-cube form four antipodal pairs. Give each pair one colour. Each pair contains one vertex of each parity. At position $i$ the parity of the omitted bits is
$$
s_i=i+\operatorname{wt}(b_i)\pmod 2
$$
after fixing the parity of the starting full vertex. A translation in one omitted coordinate exchanges the two starting parities. Two private corners of opposite parity are adjacent precisely when their colours differ. Two corners of the same parity are identical precisely when their colours agree.

## Exact criterion

For positions $i<j$ apply the following requirements. Unlisted pairs impose no equality or inequality.

| Projected sites | Positions | Required relation of colours |
|---|---|---|
| Equal | Consecutive | Different |
| Equal | Nonconsecutive with $s_i=s_j$ | Different |
| Equal | Nonconsecutive with $s_i\ne s_j$ | Equal |
| Adjacent | Consecutive | Equal |
| Adjacent | Nonconsecutive with $s_i=s_j$ | Different |

Contract all required equalities. Join two resulting classes for every required inequality. A loop rules out a lift. Otherwise **the projected sequence lifts to an induced path exactly when this graph is four-colourable**. Each proper labelled four-colouring yields exactly one lift with the chosen starting parity. For a nonempty sequence the number of lifts allowing either starting parity is $2P_G(4)$, where $P_G$ is the chromatic polynomial. Indeed, recovering the unique private corner of the given parity and colour satisfies the cube adjacency and distinctness requirements at every pair of positions. Conversely, the omitted coordinates of any valid path give just such a colouring.

For example, the four-dimensional path with vertices $0,1,3,7,6,14,12,13$ has seven edges. Retaining the most significant bit gives $0,0,0,0,0,1,1,1$. Choosing the omitted antipodal pairs represented by $0,3,5,6$ in that order, the corresponding colours along the path are $0,3,1,0,3,3,1,2$. Every nonconsecutive pair satisfies the table, including the first and fourth positions, which share a projected site and whose omitted vertices are antipodal.

## Search

Project each donor in each selected triple of directions. For a private insertion repeat a projected site and recompute the omitted coordinates of the entire path. For an ordinary insertion follow one of the retained axes and translate the remaining projected suffix along it, again recomputing all omitted coordinates. The two-private-insertion search repeats two sites, which may coincide. A successful path is independently read back, compared with the proposed projection and checked for distinct vertices, consecutive unit steps and all possible nonconsecutive adjacencies. The vertex order supplies a construction. Unfinished four-colouring searches are counted separately. [Equality contraction and colouring](Colour.cs) · [Independent witness reader](colour.py)

## Rebuilding both ends around a redrawn interval

Keep the projection of a donor interval on six axes at every one of its positions. Enumerate all proper four-colourings up to permuting the names of the four antipodal pairs. Every permutation of the four colours is realised by a private cube isometry preserving parity. It suffices to lift one representative of each orbit and to fix one starting parity, since a private translation exchanges the parities. Equivalent projected words may be identified under translation, permutation of the retained axes and reversal. Equivalent full lifted cores may likewise share a free-tail search. Clearing the bounded cache only repeats work.

From each retained core the enumeration grows the left tip one step at a time. At every left choice it grows the right tip exhaustively. A new vertex must be free and adjacent only to the present tip among the vertices already selected. Any pair of exterior tails can be added in that order. The search stops at the first 192-edge witness, or after all choices have been explored. Each positive example is checked independently against the cube adjacency relation and the original projection. [Free-tail implementation](ColourGrow.cs) · [Witness verification](grow.py)

For the full 1,173-donor archive there were 2,277,240 choices of donor interval and coordinate triple at 168 edges. These led to 1,237,908 searches after within-batch caching, 1,754,386 colourings up to symmetry and 19,070,412 free-tail visits. Every colouring search finished. All reachable 190- and 191-edge shapes belonged to the archive and no 192-edge path occurred. Comparing a transition sequence on the six retained coordinates fixes each ordinary move and its position; a move on any of the three omitted axes is visible as a repeated site. Thus matching an interval in this theorem permits adjusting all omitted moves throughout that interval, independently of the subsequent free extension. [Seven batch ledgers and aggregate](../checkpoint.json)

The direct insertion calculation allowed one slot between any adjacent transitions, including the two ends. It covered all $131\cdot84\cdot192\cdot7=14{,}789{,}376$ dimension-nine cases. The $7$ possibilities are a move on one of the six retained coordinates, or a move on an omitted coordinate. The latter choice allows all three omitted axes in the colouring. Every case finished. A positive calculation in dimension eight reconstructed the 98-edge optimum after two insertions into a 96-edge donor. [Eight-dimensional 98-edge reconstruction](q8-two-0-3-axes0-255-cap5000.json) · [Known nine-dimensional witness recovered by one insertion](control9-end-0-1-axes0-511-cap100000.json)

## Four omitted coordinates

For $Q_4$, label each private vertex by its first three private bits. The missing fourth bit follows from the required parity. Two labels on opposite parity sides represent adjacent private vertices exactly when their three-bit Hamming distance is zero or one. Distances two and three therefore exclude a private edge. On the same side equal labels mean equality of private vertices. These rules give a finite constraint problem with eight possible labels per position. A translation and permutation of the private axes may fix both the initial three-bit label and that after the first private move to zero. The resulting procedure can construct paths or record a partial search. [Eight-label enumeration](Four.cs)

Two positive controls recovered Carlson's 98-edge path and the 191-edge nine-dimensional reference after deleting and restoring the last step. For archived donor 67 the 1,152 insertions with private axes 0 through 3 gave no 192-edge lift, with every case finished. A separate run inserting a private move at either end over every four-axis choice decided 250 of 252 cases. The other two reached the colouring limit. [Four-axis insertions](records-all-67-68-axes15-15-cap100-four.json) · [Endpoint trials](records-end-67-68-axes0-511-cap300-four.json)

All seven paths outside the 168-edge closure were also used as donors at core length 148, with all three-axis redrawings and unrestricted free ends. This census completed 910,227,558 free-tail visits and produced only archived shapes at 190 or above, with maximum 191. Its 189-edge outputs can be used for successive reconstructions. [Seven-donor census and witnesses](grow-new189-148-0-7-step1-cap150000-harvest.json)
