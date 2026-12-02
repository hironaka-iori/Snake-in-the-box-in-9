/- Independent switches between two donor sequences.

A relation on a pair of chronological indices and their two chosen values
specifies when that pair is forbidden. The conclusion requires only symmetry
under exchanging the two indices and their values.
-/
namespace DonorSwitch

universe u v
variable {I : Type u} {V : Type v}

inductive Reach (edge : I → I → Prop) : I → I → Prop where
  | here (i) : Reach edge i i
  | step {i j k} : Reach edge i j → edge j k → Reach edge i k

def Cover (defect : I → I → Prop) (sites : I → Prop) : Prop :=
  ∀ i j, defect i j → sites i ∨ sites j

def Closed (edge : I → I → Prop) (sites : I → Prop) : Prop :=
  ∀ i j, edge i j → sites i → sites j

private theorem carry {edge : I → I → Prop} {sites : I → Prop}
    (closed : Closed edge sites) {i j} (walk : Reach edge i j)
    : sites i → sites j := by
  induction walk with
  | here => exact id
  | step walk edge ih => exact fun start => closed _ _ edge (ih start)

theorem cover_separation (first second edge : I → I → Prop) :
    (∃ s, Cover first s ∧ Cover second (fun j => ¬ s j) ∧ Closed edge s) ↔
    ∃ left right, Cover first left ∧ Cover second right ∧
      ∀ i j, left i → right j → ¬ Reach edge i j := by
  constructor
  · rintro ⟨s, hf, hs, hc⟩
    exact ⟨s, fun j => ¬ s j, hf, hs,
      fun _ _ hi hj walk => hj (carry hc walk hi)⟩
  · rintro ⟨left, right, hf, hs, separated⟩
    let s := fun j => ∃ i, left i ∧ Reach edge i j
    have contains : ∀ i, left i → s i := fun i h => ⟨i, h, .here i⟩
    have excludes : ∀ j, right j → ¬ s j := by
      rintro j v ⟨i, u, walk⟩
      exact separated i j u v walk
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i j h
      exact (hf i j h).elim (fun u => .inl (contains i u)) (fun u => .inr (contains j u))
    · intro i j h
      exact (hs i j h).elim (fun v => .inl (excludes i v)) (fun v => .inr (excludes j v))
    · rintro i j arc ⟨k, hk, walk⟩
      exact ⟨k, hk, .step walk arc⟩

noncomputable def choose (a b : I → V) (s : I → Prop) (i : I) : V := by
  classical
  exact if s i then b i else a i

theorem two_donor_switch (a b : I → V) (bad : I → I → V → V → Prop)
    (symmetric : ∀ i j x y, bad i j x y → bad j i y x) :
    (∃ s, ∀ i j, ¬ bad i j (choose a b s i) (choose a b s j)) ↔
    ∃ left right,
      Cover (fun i j => bad i j (a i) (a j)) left ∧
      Cover (fun i j => bad i j (b i) (b j)) right ∧
      ∀ i j, left i → right j → ¬ Reach (fun p q => bad p q (b p) (a q)) i j := by
  classical
  apply Iff.trans ?_ (cover_separation _ _ _)
  constructor
  · rintro ⟨s, good⟩
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i j conflict
      by_cases hi : s i
      · exact .inl hi
      · right
        apply Classical.byContradiction
        intro hj
        exact good i j (by simpa [choose, hi, hj] using conflict)
    · intro i j conflict
      by_cases hi : s i
      · right
        intro hj
        exact good i j (by simpa [choose, hi, hj] using conflict)
      · exact .inl hi
    · intro i j arc hi
      apply Classical.byContradiction
      intro hj
      exact good i j (by simpa [choose, hi, hj] using arc)
  · rintro ⟨s, hf, hs, hc⟩
    refine ⟨s, ?_⟩
    intro i j conflict
    by_cases hi : s i <;> by_cases hj : s j
    · exact (hs i j (by simpa [choose, hi, hj] using conflict)).elim
        (fun ni => ni hi) (fun nj => nj hj)
    · exact hj (hc i j (by simpa [choose, hi, hj] using conflict) hi)
    · exact hi (hc j i (symmetric i j _ _ (by simpa [choose, hi, hj] using conflict)) hj)
    · exact (hf i j (by simpa [choose, hi, hj] using conflict)).elim hi hj

end DonorSwitch
