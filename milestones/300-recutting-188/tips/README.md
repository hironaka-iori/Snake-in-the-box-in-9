# Extending an even path by four edges

Let \(P\) be an embedded even-length induced path with at least two edges. Choose a legal first addition \(a\) at one end and \(c\) at the other. An addition is legal if its only neighbour on \(P\) is the corresponding endpoint. Write \(N[P]\) for the path and all its neighbours, and put \(B_a=N(a)\setminus N[P]\), \(B_c=N(c)\setminus N[P]\).

For these first additions, the number of paths extending \(P\) by two edges at each end is

\[
|B_a\setminus B_c|\,|B_c\setminus B_a|.
\]

Each outer site must touch only its own first addition. The exclusive sets are disjoint, and their vertices have the same parity. The two choices therefore give an induced path. A common site in \(B_a\cap B_c\) instead gives an induced cycle four edges longer than \(P\). Each cycle with the specified arc and tips determines its unique common site. Consequently a 192-edge snake exists exactly when some 188-edge snake admits such a pair of first tips with both differences nonempty.

## The 6,558 recognised 188-edge shapes

A shape is recognised if some coordinate split has both occupied facets in the Round 299 closed catalogue. The complete join census supplies one representative per shape. The centred formula was compared with direct endpoint growth for each. Direct growth also covers the other four allocations of four vertices between the ends. [Input census](../level-1-summary.json) · [Endpoint results](joins.json) · [51 new 189-edge paths outside the Round 299 closure](joins-witnesses.jsonl.gz)

| Restriction preventing a centred 192-edge path | Shapes |
|---|---:|
| At least one end admits no first addition | 5,954 |
| First additions exist at both ends, but no choice permits two steps at both ends separately | 508 |
| Individually legal two-step arms conflict across the ends | 96 |

The greatest length reached by adding at most four vertices was 188 for 2,956 shapes, 189 for 2,423, 190 for 844 and 191 for 335. Since every allocation of four new vertices was considered, all longer extensions are excluded. An unrestricted 192-edge path must have an outside-catalogue facet in each of its five 188-edge windows and in every coordinate direction. The 45 requirements apply simultaneously.

## Which coils can close

The 96 remaining cores account for 114 individually possible arm pairs. In 96 the second vertices coincide. In the other 18 the second vertices differ and exactly one extra edge produces a coil with a pendant vertex. There are precisely 96 distinct choices of a core, its two first tips and a common closing vertex. The saved permutations and translations map all 96 resulting cycles onto the published 192-edge coil. The 192 consecutive 188-edge arcs of that coil have exactly these 96 shapes up to isometry. A longer induced cycle would have at least 194 edges and a recognised arc could be extended along it to an excluded 192-edge path. Thus among induced cycles of at least 192 edges, even one recognised arc identifies the published coil. [Explicit mappings, conflicts and missing 191-edge shapes](geometry.json) · [Published coil](../../243-coil-opening/coil9.json) · [Independent checker](../audit/tip_coils.py)

Exactly 129 of the 131 archived 191-edge shapes have a recognised 188-edge window. The two exceptions are archive rows 127 and 128, counted from zero. All four windows of each have at least one absent facet in every split, although all 18 facets of each whole donor belong to the catalogue. The mapping record includes the actual catalogue index of each matching facet and a null entry for each absent pattern.

Rows 127 and 128 have endpoint distance seven and sorted coordinate transition counts \((2,3,7,19,21,25,29,33,52)\). These invariants identify them within the 131-shape archive. The only other rows using an axis at least 50 times are 129 and 130. Both have endpoint distance five and sorted counts \((2,3,7,20,20,25,29,33,52)\).

## Controls

- Among all 2,541 inequivalent 188-edge windows of the archived 190- and 191-edge donors, endpoint growth reached all 1,042 archived 190s and all 131 archived 191s. It also reached 629 different 189-edge shapes outside the Round 299 closure. These controls include windows that cannot themselves be obtained by joining two closed-catalogue facets. [Archive-window results](archive.json) · [New 189-edge witnesses](archive-witnesses.jsonl.gz)
- All 3,789 shapes in the original closed family give 5,268 distinct 188-edge windows. Their maximum extensions are 189 for 2,727 windows, 190 for 2,072 and 191 for 469. They supply 642 distinct 189-edge shapes outside that family, 35 of which also arise from the recognised cores. The two collections of new 189-edge endpoint witnesses thus give 658 shapes. [All closed-family windows](closure.json) · [642 verified 189-edge witnesses](closure-witnesses.jsonl.gz)
- Carlson's central 94-edge path in eight dimensions has exactly one pair of individually legal two-step arms. That pair reconstructs the recorded 98-edge path. [Control](control.json)

The counts above use one embedded representative per central path shape. The reported witnesses specify the input row and each added vertex in order from its endpoint outwards. [Endpoint enumeration](extend.py) · [Cube-isometry and facet membership checks](geometry.py)
