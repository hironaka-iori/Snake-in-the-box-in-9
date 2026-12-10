import Init

namespace SnakeSplice

/-- For each vertex, read the parity of the horizontal edges incident to it.
The initial bit is the edge entering the first vertex; the supplied bits are
the successive edges leaving the vertices. -/
def marks (incoming : Bool) : List Bool → List Bool
  | [] => []
  | outgoing :: rest => (incoming ^^ outgoing) :: marks outgoing rest

/-- Reconstruct successive horizontal edges from the incidences at vertices. -/
def reconstruct (incoming : Bool) : List Bool → List Bool
  | [] => []
  | mark :: rest =>
      let outgoing := incoming ^^ mark
      outgoing :: reconstruct outgoing rest

private theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem reconstruct_marks (incoming : Bool) (edges : List Bool) :
    reconstruct incoming (marks incoming edges) = edges := by
  induction edges generalizing incoming with
  | nil => rfl
  | cons e rest ih => simp only [marks, reconstruct, cancel, ih]

theorem marks_reconstruct (incoming : Bool) (labels : List Bool) :
    marks incoming (reconstruct incoming labels) = labels := by
  induction labels generalizing incoming with
  | nil => rfl
  | cons m rest ih => simp only [reconstruct, marks, cancel, ih]

theorem unique_horizontal_edges (incoming : Bool) (a b : List Bool)
    (h : marks incoming a = marks incoming b) : a = b := by
  simpa only [reconstruct_marks] using congrArg (reconstruct incoming) h

theorem unique_two_parents (a b c d : List Bool)
    (hab : marks false a = marks false b)
    (hcd : marks false c = marks false d) : a = b ∧ c = d :=
  ⟨unique_horizontal_edges false a b hab, unique_horizontal_edges false c d hcd⟩

#print axioms reconstruct_marks
#print axioms marks_reconstruct
#print axioms unique_horizontal_edges
#print axioms unique_two_parents

end SnakeSplice
