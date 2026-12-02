# Dense faces of the near-record snakes

Every one of the 131 archived 191-edge snakes in the nine-cube contains saturated four- and five-dimensional faces. Each has **7 to 31 saturated five-faces**. None has a saturated six-face. The published 192-edge coil has 28 saturated five-faces and attains only 29 vertices in a six-face. The four-, five- and six-face saturation occupancies are 8, 16 and 32. These counts describe the stated witnesses. [Complete occupancy tables](TABLES.md)

The eight-dimensional comparison includes 434 shapes of length 96, 25 shapes of length 97 and Carlson's shape of length 98. Every path has a saturated four-face. At dimension five, 246 of the 434 length-96 shapes and 11 of the 25 length-97 shapes attain saturation. Carlson's snake has exactly one saturated five-face, consisting of eight parallel edges. The same type occurs in 185 of the 434 length-96 shapes. The eleven 96-edge and three 97-edge donors from round 248 are all present in the round 267 bank, as is the 98-edge path. The 18 historical 97-edge shapes are disjoint from the seven in the round 267 bank. [Source overlap](source-overlap.json)

## Which saturated five-faces occur?

Direction counts are the five numbers of occupied edges parallel to the free coordinates of the face, sorted in ascending order. These counts distinguish all six isometry classes of saturated five-faces. The number of components is the number of visits of the snake to the face; every length in the next column counts vertices in one visit.

| Direction counts | Component sizes | Number of saturated faces on the 131 records | Record snakes containing the type | Faces on the coil |
|---|---|---:|---:|---:|
| 0, 2, 2, 4, 4 | 7, 7, 1, 1 | 0 | 0 | 0 |
| 0, 0, 2, 2, 6 | 5, 5, 2, 2, 1, 1 | 846 | 131 | 8 |
| 0, 0, 4, 4, 4 | 4, 4, 4, 4 | 569 | 131 | 6 |
| 0, 0, 0, 4, 4 | 3, 3, 3, 3, 1, 1, 1, 1 | 975 | 131 | 10 |
| 0, 0, 0, 0, 8 | Eight components of size 2 | 443 | 131 | 4 |
| 0, 0, 0, 0, 0 | Sixteen components of size 1 | 4 | 4 | 0 |

The absent type has 960 labelled placements among the 1,772 saturated five-dimensional forests, the largest orbit. It also occurs zero times in all the eight-dimensional comparison paths. Requiring this type gives a construction search that cannot return a previous record shape. The all-isolated type distinguishes four particular records, although all four of the other types occur in every record. [Enumeration of the six types](../direct_faces.json) · [Face histograms and component partitions](histograms.json)

## Near-saturated six-faces

Ten of the 131 record paths reach 31 vertices in a six-face, in exactly one face each. All ten have the same component-size partition, \(5,5,5,4,2,2,2,2,1,1,1,1\). Two of the 434 eight-dimensional 96-edge snakes also reach 31 vertices, with fifteen components of size two and a singleton. Neither the eight-dimensional optimum nor the nine-dimensional coil attains 31. All twelve observed 31-vertex faces have exactly one completion to a 32-vertex induced linear forest. In each case the missing vertex has exactly one neighbour on the full snake. Its neighbour is internal, so adding the missing vertex creates a vertex of degree three. [Complete local extensions and attachment indices](q6-completions.json) · [Completion enumeration](near.py)

The [individual profiles](per-witness.json.gz) provide each witness's occupancy histogram in every dimension from four through eight, saturated and one-short face counts and component-size partitions, and the first labelled example in each nonempty dense category. Coordinates and run starting indices are zero-based. The source hashes are stored alongside the profiles.
