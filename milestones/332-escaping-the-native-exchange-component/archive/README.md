# Far supports from aligned 191-edge paths

**The exact maximum is 191 edges across these 2,076 unmodified far supports and four arm-extension choices.** The native facet must consist of the two marked fixed arms and exactly one nonterminal return in each of their separate compartments. Both return paths and their four tips may vary freely within those compartments. Four independently checked 191-edge snakes attain the bound with site 42 added to the shorter fixed arm. The bound allows all return lengths. The list of four attaining snakes below concerns two returns of maximum native lengths 13 and 35.

The 131-entry 191-edge bank contains 127 donors with a complete nonterminal run isometric to the prescribed 13-edge return. The four absent donors are numbered 127 through 130. For each eligible run, try both orientations of the target. The transition word and the normal coordinate of the return determine the images of the used axes. Permute the unused axes, set the translation using the first site and map the complete vertex sequence. The 4,974 labelled alignments give 2,076 distinct opposite-facet supports. Support identifiers are zero-based indices in increasing order of the integer bit mask in this enumeration. The reference archive-18 support is 593. [All distinct supports and source isometries](far-alignments.json.gz) · [Placement enumeration](placements.py)

## Exact upper bound for the unmodified far supports

Write $F$ for the far support. The two fixed arms have 49 native sites combined, plus one for each optional extension 42 and 193. The two native returns can contribute at most 14 and 36 sites by the independently verified compartment maxima. A 192-edge target therefore requires at least 94, 93 or 92 far sites if zero, one or two extensions are used. Every interior site of a fixed native arm forbids its far mirror. At a tip where the far mirror is present, that far vertex can have at most one horizontal neighbour in $F$, as it also meets the native tip. The following disjoint rejections exhaust the archive.

| Extra native sites | Far support too small | Far mirror of a fixed interior | Too many far neighbours at a fixed crossing | Left |
|---|---:|---:|---:|---:|
| Neither | 1,986 | 90 | 0 | 0 |
| 42 | 1,722 | 352 | 2 | 0 |
| 193 | 1,722 | 354 | 0 | 0 |
| 42 and 193 | 1,308 | 768 | 0 | 0 |

The two exceptional supports in the second row are 594 and 595. In 594 the mirror of tip 42 has two horizontal neighbours. In 595 the mirror of tip 36 has two. Thus all four rows exclude every path of at least 192 under the stated hypotheses. [Counts](forest-192.json) · [Threshold screen](forest.py) · [Independent compartment count](../../331-rebuilding-the-longer-return/audit/README.md)

## Realised paths with both maximum native returns

| Far support | Index of 35-edge native return | Isometric 191-edge record |
|---:|---:|---:|
| 507 | 569 | 100 |
| 564 | 392 | 79 |
| 593 | 392 | 18 |
| 596 | 392 | 41 |

For each choice of fixed arms we compared every $F$ with all choices of the maximum returns, 858 for choices without 193 and 24 with 193. We required both return-tip mirrors and forbade all four native interiors' mirrors. Fifteen pairs survive these checks under each of the first two arm choices. None survives when 193 is present. Only the four in the table induce a connected path. For each we saved the ordered vertices and checked all 18,336 pairs. [Exact cases and witness filenames](exact-unmodified.json) · [Reconstruction](exact.py)

## Priorities for opposite-facet changes

For each support and maximum-length pair with native occupation $N$, let $D$ be the far sites opposite native interiors and let $P$ consist of the four required mirrors of the two nonterminal returns. At least $d=|F\cap D|$ far sites must be removed. At least $\max\{|P\setminus F|,193-|N|-|F|+d\}$ must be inserted. The rankings first minimise the sum of these lower bounds over the long returns, then minimise the removals. They list every tie. The indicated edit counts are necessary, and additional changes may be required for connectivity or degrees. [All rankings](all-ranks.json.gz) · [Fully labelled leading candidates](best-far.json) · [Degree and connectivity obstructions](defects.json)

- With 42, support 507 differs from the archive-18 support at 24 far sites and already realises 191 with long return 569. Supports 564 and 596 each differ from the reference at four far sites and also realise 191.
- With 42, support 595 consists of 593 together with 294. Its 193-vertex union with long return 392 is connected and has one degree-three site, 292, adjacent to 36, 294 and 420. Deleting 294 restores the 191-edge reference. Support 594 differs from the reference in five far sites and has additional branching obstructions.
- With 193, each surviving long return requires at least two mirror deletions from each aligned support. The two best supports 522 and 655, from records 123 and 124 respectively, attain a two-deletion and one-insertion bound with long return 410. Both have a compulsory fixed-interior mirror at 408. Their edited candidate unions still have several branches. This bound is specific to the maximum-length native returns.

For the exact fixed arms with 42 alone, the earlier variable-return calculation bounded all completions within three removals and three insertions of support 593 by 191. If an alternative support is missing $r$ original sites and contains $s$ fresh sites, a further $u$ removals and $v$ insertions give at most $r+u$ removals and $s+v$ insertions relative to 593. Thus this earlier calculation covers three removals and two insertions from 595, one removal with no insertion from 594, and one of each from 564 or 596. The latter two reach 191 in these smaller neighbourhoods. Support 507 is twelve removals and twelve insertions away. [Prior exact computation](../../331-rebuilding-the-longer-return/fixed-far-record18-42-3-3.json)

**The exact maximum remains 191 under up to three removals and three insertions from support 507, with site 42 added to the shorter fixed arm.** The two fixed arms are exact. One nonterminal native return in each compartment may have arbitrary length and either pair of tips. The calculation examined 16,378,654 candidate far supports, found 17,796 admissible forests and considered 70 compatible crossing assignments. The attaining sequence is isometric to record 100. The first start window expired below the project memory threshold. The later guarded run completed in 10.89 seconds. [Bounded result](campaign-f507-final.json) · [Ordered attaining witness](bounded-witness-191-946e86ba69b7.json) · [Resource receipt](campaign-f507-final-144245986961.receipt.json) · [Procedure](campaign.py)

A separate replay reconstructed all 2,076 distinct far supports from the archived sequences and verified the three threshold obstructions directly. The witness replay also checks each saved full-cube construction in Round 332 against every pair in its ordered vertex sequence. [Threshold replay](threshold-replay.json) · [Independent witness checks](witness-replay.json)
