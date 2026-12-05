module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.ComponentDecompositions
public import Papers.arxiv_2305_03163.Z2Normable

import Mathlib.Tactic.FinCases

/-!
# Dihedral Double Spaces $D_n$

Formalizes Example `\ref{Dn}` from Section 5 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś,
and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1230–1254) under standard Lean axioms.

## Main declarations

- `DihedralDoubleSpace`, `DihedralDoubleSpace.equivProd`, `card_dihedralDoubleSpace`,
  `DihedralDoubleSpace.distFun`, `DihedralDoubleSpace.distFun_def`,
  `DihedralDoubleSpace.distFun_same`, `DihedralDoubleSpace.distFun_zero_one`,
  `DihedralDoubleSpace.distFun_one_zero`, `dihedralDoubleMetricSpace`,
  `DihedralDoubleSpace.dist_eq`: the metric spaces $D_n = C_n \times 2$ with inter-copy distances
  $q : \mathrm{Fin}\;n \to \mathbb{R}$.
- `cycleSpace_one_le_dist_of_ne`, `cycleSpace_dist_le_half`: elementary distance bounds on
  `CycleSpace n`.
- `standardDihedralQ`, `standardDihedralQ_gt`, `standardDihedralQ_abs_sub_le`,
  `standardDihedralQ_injective`: standard choice $q_k = \lfloor n / 2 \rfloor + 1 + k / n$.
- `CycleSpace.isIsoscelesGenerated`, `CycleSpace.not_isIsoscelesGenerated_two`:
  isosceles-generation of $C_n$ for $n \ne 2$ and failure at $n = 2$.
- `DihedralDoubleSpace.rot`, `DihedralDoubleSpace.reflFlip`,
  `DihedralDoubleSpace.isHomogeneousOfDegree_one`, `dihedralDouble_b_eq_of_isoGen`,
  `dihedralDouble_isoGen_iff`, `DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid`,
  `DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid_two`,
  `DihedralDoubleSpace.isUniquelyHomogeneousOfDegree_one`,
  `DihedralDoubleSpace.natCard_autFixSubgroup`,
  `DihedralDoubleSpace.not_surjective_componentRestrictHom`,
  `DihedralDoubleSpace.not_isBooleanMetricSpace`, `DihedralDoubleSpace.not_isZ2Normable`:
  automorphisms, isosceles-generated component counts, non-surjectivity of $\rho_C$ for
  $n \ge 3$, and non-Booleanity for $n \ge 3$.

## Source correspondence

- `\label{Dn}` (`main.tex` lines 1230–1254): `DihedralDoubleSpace`, `dihedralDoubleMetricSpace`,
  `standardDihedralQ`, `CycleSpace.isIsoscelesGenerated`, `DihedralDoubleSpace.rot`,
  `DihedralDoubleSpace.reflFlip`, `DihedralDoubleSpace.isHomogeneousOfDegree_one`,
  `DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid`,
  `DihedralDoubleSpace.natCard_autFixSubgroup`,
  `DihedralDoubleSpace.not_surjective_componentRestrictHom`,
  `DihedralDoubleSpace.not_isBooleanMetricSpace`.

## Formalization Notes

- Boundary case in `\label{Dn}` (`arXiv:2305.03163`, `main.tex` lines 1230–1253): the example is
  stated for all $n \in \mathbb{N}_+$, asserting that $C_n$ is isosceles-generated, $D_n$ has
  $2$ isosceles-generated components, and $\rho : \mathrm{Aut}_*(D_n) \to \mathrm{Aut}(C_n)$ is
  not surjective. For $n = 2$, $C_2$ is isosceles-free rather than isosceles-generated
  (`CycleSpace.not_isIsoscelesGenerated_two`) and $D_2$ is isosceles-free with $4$ singleton
  components (`DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid_two`); for $n = 1$,
  $|\mathrm{Aut}(C_1)| = 1$ so $\rho$ is trivially surjective. All claims hold verbatim for
  $n \ge 3$ (`DihedralDoubleSpace.not_surjective_componentRestrictHom`,
  `DihedralDoubleSpace.not_isBooleanMetricSpace`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Dihedral double spaces $D_n$ -/

section DihedralDoubleExample

/-- The dihedral double space $D_n = C_n \times \{0, 1\}$. -/
@[ext]
structure DihedralDoubleSpace (n : ℕ) where
  /-- Vertex coordinate in $C_n$. -/
  i : Fin n
  /-- Copy index in $\{0, 1\}$. -/
  b : Fin 2
  deriving DecidableEq

/-- Canonical equivalence between `DihedralDoubleSpace n` and `Fin n × Fin 2`. -/
def DihedralDoubleSpace.equivProd (n : ℕ) : DihedralDoubleSpace n ≃ Fin n × Fin 2 :=
  ⟨fun p ↦ (p.i, p.b), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `DihedralDoubleSpace n`. -/
instance (n : ℕ) : Fintype (DihedralDoubleSpace n) :=
  Fintype.ofEquiv (Fin n × Fin 2) (DihedralDoubleSpace.equivProd n).symm

/-- Nonemptiness of `DihedralDoubleSpace n` for positive $n$. -/
instance (n : ℕ) [NeZero n] : Nonempty (DihedralDoubleSpace n) := ⟨⟨0, 0⟩⟩

@[simp, grind =]
theorem card_dihedralDoubleSpace (n : ℕ) : Fintype.card (DihedralDoubleSpace n) = n * 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Distinct vertices in `CycleSpace n` lie at distance at least $1$. -/
theorem cycleSpace_one_le_dist_of_ne {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    (1 : ℝ) ≤ dist (⟨i⟩ : CycleSpace n) ⟨j⟩ := by
  rw [CycleSpace.dist_eq]; have hi := i.isLt; have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  exact_mod_cast (by omega : 1 ≤ min (Int.natAbs ((i : ℤ) - j)) (n - Int.natAbs ((i : ℤ) - j)))

/-- Distance between vertices of `CycleSpace n` is at most $\lfloor n / 2 \rfloor$. -/
theorem cycleSpace_dist_le_half {n : ℕ} [NeZero n] (i j : Fin n) :
    dist (⟨i⟩ : CycleSpace n) ⟨j⟩ ≤ ((n / 2 : ℕ) : ℝ) := by
  have hm := dist_mem_distSet (⟨i⟩ : CycleSpace n) ⟨j⟩; rw [CycleSpace.distSet_eq n] at hm
  rcases hm with ⟨k, hk, heq⟩; rw [Finset.mem_coe, Finset.mem_range] at hk; rw [← heq]
  exact_mod_cast Nat.le_of_lt_succ hk

/-- Distance function on `DihedralDoubleSpace n` parametrized by inter-copy weights `q`. -/
noncomputable def DihedralDoubleSpace.distFun {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (p r : DihedralDoubleSpace n) : ℝ :=
  if p.b = r.b then dist (⟨p.i⟩ : CycleSpace n) ⟨r.i⟩
  else if p.b = 0 then q (r.i - p.i) else q (p.i - r.i)

/-- Definitional expansion of `DihedralDoubleSpace.distFun`. -/
theorem DihedralDoubleSpace.distFun_def {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (p r : DihedralDoubleSpace n) :
    DihedralDoubleSpace.distFun q p r =
      (if p.b = r.b then dist (⟨p.i⟩ : CycleSpace n) ⟨r.i⟩
       else if p.b = 0 then q (r.i - p.i) else q (p.i - r.i)) := rfl

@[simp, grind =]
theorem DihedralDoubleSpace.distFun_same {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    {p r : DihedralDoubleSpace n} (h : p.b = r.b) :
    DihedralDoubleSpace.distFun q p r = dist (⟨p.i⟩ : CycleSpace n) ⟨r.i⟩ := by
  simp [DihedralDoubleSpace.distFun, h]

@[simp, grind =]
theorem DihedralDoubleSpace.distFun_zero_one {n : ℕ} [NeZero n] (q : Fin n → ℝ) (i j : Fin n) :
    DihedralDoubleSpace.distFun q ⟨i, 0⟩ ⟨j, 1⟩ = q (j - i) := by
  simp [DihedralDoubleSpace.distFun]

@[simp, grind =]
theorem DihedralDoubleSpace.distFun_one_zero {n : ℕ} [NeZero n] (q : Fin n → ℝ) (i j : Fin n) :
    DihedralDoubleSpace.distFun q ⟨i, 1⟩ ⟨j, 0⟩ = q (i - j) := by
  simp [DihedralDoubleSpace.distFun]

/-- Metric space structure on `DihedralDoubleSpace n` induced by inter-copy distances `q`. -/
@[instance_reducible]
noncomputable def dihedralDoubleMetricSpace {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) : MetricSpace (DihedralDoubleSpace n) where
  dist := DihedralDoubleSpace.distFun q
  dist_self p := by simp [DihedralDoubleSpace.distFun]
  dist_comm p r := by
    rcases p with ⟨_, bp⟩; rcases r with ⟨_, br⟩
    dsimp only [DihedralDoubleSpace.distFun]; fin_cases bp <;> fin_cases br <;> simp [dist_comm]
  dist_triangle p s r := by
    rcases p with ⟨ip, bp⟩; rcases s with ⟨is, bs⟩; rcases r with ⟨ir, br⟩
    dsimp only [DihedralDoubleSpace.distFun]
    have htri1 : ∀ (a b x y : Fin n), (x = y → a = b) →
        q a ≤ dist (⟨x⟩ : CycleSpace n) ⟨y⟩ + q b := fun a b x y heq ↦ by
      by_cases hxy : x = y; · subst hxy; rw [heq rfl, dist_self, zero_add]
      · linarith [cycleSpace_one_le_dist_of_ne hxy, abs_sub_le_iff.mp (hq_sub a b)]
    have htri2 : ∀ (a b x y : Fin n), dist (⟨x⟩ : CycleSpace n) ⟨y⟩ ≤ q a + q b := fun a b x y ↦ by
      linarith [cycleSpace_dist_le_half x y, hq_gt a, hq_gt b]
    fin_cases bp <;> fin_cases bs <;> fin_cases br <;> simp only [Fin.isValue, Fin.zero_eta,
      Fin.mk_one, zero_ne_one, one_ne_zero, ite_true, ite_false]
    · exact dist_triangle (⟨ip⟩ : CycleSpace n) ⟨is⟩ ⟨ir⟩
    · exact htri1 (ir - ip) (ir - is) ip is (fun h ↦ by subst h; rfl)
    · exact htri2 (is - ip) (is - ir) ip ir
    · rw [add_comm]; exact htri1 (ir - ip) (is - ip) is ir (fun h ↦ by subst h; rfl)
    · rw [add_comm]; exact htri1 (ip - ir) (ip - is) is ir (fun h ↦ by subst h; rfl)
    · exact htri2 (ip - is) (ir - is) ip ir
    · exact htri1 (ip - ir) (is - ir) ip is (fun h ↦ by subst h; rfl)
    · exact dist_triangle (⟨ip⟩ : CycleSpace n) ⟨is⟩ ⟨ir⟩
  eq_of_dist_eq_zero {p r} h := by
    rcases p with ⟨ip, bp⟩; rcases r with ⟨ir, br⟩
    dsimp only [DihedralDoubleSpace.distFun] at h; fin_cases bp <;> fin_cases br <;> first
      | (simp only [ite_true, dist_eq_zero] at h
         exact DihedralDoubleSpace.ext (congrArg CycleSpace.val h) rfl)
      | (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero,
          ite_false, ite_true] at h
         exact absurd h (lt_of_le_of_lt (Nat.cast_nonneg _) (hq_gt _)).ne')

/-- Closed-form distance formula on `DihedralDoubleSpace n`. -/
theorem DihedralDoubleSpace.dist_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (p r : DihedralDoubleSpace n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    dist p r = DihedralDoubleSpace.distFun q p r := rfl

/-- The standard inter-copy distance choice $q_k = \lfloor n / 2 \rfloor + 1 + k / n$. -/
noncomputable def standardDihedralQ (n : ℕ) (k : Fin n) : ℝ :=
  (n / 2 : ℕ) + 1 + (k.1 : ℝ) / n

/-- Lower bound $\lfloor n / 2 \rfloor < q_k$ for `standardDihedralQ`. -/
theorem standardDihedralQ_gt (n : ℕ) (k : Fin n) :
    ((n / 2 : ℕ) : ℝ) < standardDihedralQ n k := by
  dsimp only [standardDihedralQ]
  linarith [div_nonneg (Nat.cast_nonneg k.1) (Nat.cast_nonneg (α := ℝ) n)]

/-- Step bound $\lvert q_i - q_j \rvert \le 1$ for `standardDihedralQ`. -/
theorem standardDihedralQ_abs_sub_le (n : ℕ) (i j : Fin n) :
    |standardDihedralQ n i - standardDihedralQ n j| ≤ 1 := by
  dsimp only [standardDihedralQ]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [show ((n / 2 : ℕ) : ℝ) + 1 + (i.1 : ℝ) / n - (((n / 2 : ℕ) : ℝ) + 1 + (j.1 : ℝ) / n) =
      ((i.1 : ℝ) - j.1) / n by ring, abs_div, abs_of_pos hn, div_le_one hn, abs_le]
  have hi : (i.1 : ℝ) < n := Nat.cast_lt.mpr i.isLt
  have hj : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.isLt
  constructor <;> linarith [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _,
    show (0 : ℝ) ≤ j.1 from Nat.cast_nonneg _]

/-- Injectivity of `standardDihedralQ n`. -/
theorem standardDihedralQ_injective (n : ℕ) :
    Function.Injective (standardDihedralQ n) := fun i j hij ↦ by
  dsimp only [standardDihedralQ] at hij
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)).ne'
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hn).mp (by linarith)))

/-- For every $n \ge 1$ with $n \ne 2$, `CycleSpace n` is isosceles-generated. -/
theorem CycleSpace.isIsoscelesGenerated {n : ℕ} [NeZero n] (hn : n ≠ 2) :
    IsIsoscelesGenerated (CycleSpace n) := by
  rw [isIsoscelesGenerated_iff_forall_rel]; have hpos : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; have : Subsingleton (CycleSpace 1) :=
      ⟨fun a b ↦ CycleSpace.ext (Subsingleton.elim a.val b.val)⟩
    intro x y; rw [Subsingleton.elim x y]
  · have hn3 : 3 ≤ n := by omega
    have h1v : ((⟨1⟩ : CycleSpace n).val : ℕ) = 1 :=
      show 1 % n = 1 from Nat.mod_eq_of_lt (by omega)
    have hm1v : ((⟨-1⟩ : CycleSpace n).val : ℕ) = n - 1 := show (n - 1 % n) % n = n - 1 from by
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h01 : isoGenSetoid (CycleSpace n) ⟨0⟩ ⟨1⟩ := by
      refine Relation.EqvGen.rel _ _ ⟨⟨-1⟩, fun h ↦ ?_, ?_⟩
      · have heq := congrArg (fun u : CycleSpace n ↦ (u.val : ℕ)) h; rw [h1v, hm1v] at heq; omega
      · rw [CycleSpace.dist_eq, CycleSpace.dist_eq]; congr 1
        have h0z : (((⟨0⟩ : CycleSpace n).val : ℕ) : ℤ) = 0 := rfl
        have h1z : (((⟨1⟩ : CycleSpace n).val : ℕ) : ℤ) = 1 := by exact_mod_cast h1v
        have hm1z : (((⟨-1⟩ : CycleSpace n).val : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [hm1v, Int.ofNat_sub (by omega)]; rfl
        rw [h0z, h1z, hm1z]; omega
    have hstep : ∀ k : Fin n, isoGenSetoid (CycleSpace n) ⟨k⟩ ⟨k + 1⟩ := fun k ↦ by
      simpa only [CycleSpace.rot_apply, zero_add, add_comm 1 k] using
        (isInvariantSetoid_isoGenSetoid (CycleSpace n)) (CycleSpace.rot k) ⟨0⟩ ⟨1⟩ h01
    have hfrom0 : ∀ m : ℕ, isoGenSetoid (CycleSpace n) ⟨0⟩ ⟨Fin.ofNat n m⟩ := fun m ↦ by
      induction m with
      | zero => exact Relation.EqvGen.refl _
      | succ m ih =>
        rw [show (⟨Fin.ofNat n (m + 1)⟩ : CycleSpace n) = ⟨Fin.ofNat n m + 1⟩ from
          CycleSpace.ext (Fin.ext (by simp [Fin.add_def, Nat.add_mod]))]
        exact Relation.EqvGen.trans _ _ _ ih (hstep _)
    intro x y
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
      ((show (⟨Fin.ofNat n x.val.val⟩ : CycleSpace n) = x from
        CycleSpace.ext (Fin.ext (Nat.mod_eq_of_lt x.val.isLt))) ▸ hfrom0 x.val.val))
      ((show (⟨Fin.ofNat n y.val.val⟩ : CycleSpace n) = y from
        CycleSpace.ext (Fin.ext (Nat.mod_eq_of_lt y.val.isLt))) ▸ hfrom0 y.val.val)

/-- `CycleSpace 2` is isosceles-free and hence not isosceles-generated. -/
theorem CycleSpace.not_isIsoscelesGenerated_two : ¬ IsIsoscelesGenerated (CycleSpace 2) := by
  intro hgen
  have hfree : IsIsoscelesFree (CycleSpace 2) := ⟨fun {x y z} hd ↦ by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    rw [CycleSpace.dist_eq, CycleSpace.dist_eq] at hd
    exact CycleSpace.ext <| (by decide : ∀ a b c : Fin 2,
      min (Int.natAbs ((a : ℤ) - b)) (2 - Int.natAbs ((a : ℤ) - b)) =
        min (Int.natAbs ((a : ℤ) - c)) (2 - Int.natAbs ((a : ℤ) - c)) → b = c)
      x y z (Nat.cast_injective hd)⟩
  exact absurd (congrArg CycleSpace.val
    ((isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid.mp hfree ⟦⟨0⟩⟧) rfl
      (@Subsingleton.elim _ hgen ⟦⟨1⟩⟧ ⟦⟨0⟩⟧))) (by decide)

section DihedralDoubleProperties

variable {n : ℕ} [NeZero n] (q : Fin n → ℝ)
  (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k) (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1)

/-- Rotation automorphism $\Phi_k \times \mathrm{id}$ on `DihedralDoubleSpace n`. -/
noncomputable def DihedralDoubleSpace.rot (k : Fin n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    DihedralDoubleSpace n ≃ᵢ DihedralDoubleSpace n := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  exact
    { toFun := fun p ↦ ⟨p.i + k, p.b⟩, invFun := fun p ↦ ⟨p.i - k, p.b⟩
      left_inv := fun p ↦ DihedralDoubleSpace.ext (add_sub_cancel_right p.i k) rfl
      right_inv := fun p ↦ DihedralDoubleSpace.ext (sub_add_cancel p.i k) rfl
      isometry_toFun := Isometry.of_dist_eq fun p r ↦ by
        rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.dist_eq]
        dsimp only [DihedralDoubleSpace.distFun]; split_ifs
        · exact (CycleSpace.rot k).dist_eq ⟨p.i⟩ ⟨r.i⟩
        · congr 1; abel
        · congr 1; abel }

/-- Reflection-flip automorphism $\Psi_k \times \sigma$ on `DihedralDoubleSpace n`. -/
noncomputable def DihedralDoubleSpace.reflFlip (k : Fin n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    DihedralDoubleSpace n ≃ᵢ DihedralDoubleSpace n := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  have hinv : ∀ p : DihedralDoubleSpace n,
      (⟨k - (k - p.i), p.b + 1 + 1⟩ : DihedralDoubleSpace n) = p := fun p ↦
    DihedralDoubleSpace.ext (sub_sub_cancel k p.i) ((by decide : ∀ b : Fin 2, b + 1 + 1 = b) p.b)
  exact
    { toFun := fun p ↦ ⟨k - p.i, p.b + 1⟩, invFun := fun p ↦ ⟨k - p.i, p.b + 1⟩
      left_inv := hinv, right_inv := hinv
      isometry_toFun := Isometry.of_dist_eq fun p r ↦ by
        rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.dist_eq]
        rcases p with ⟨ip, bp⟩; rcases r with ⟨ir, br⟩; dsimp only [DihedralDoubleSpace.distFun]
        fin_cases bp <;> fin_cases br <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
          show (0 : Fin 2) + 1 = 1 by decide, show (1 : Fin 2) + 1 = 0 by decide,
          one_ne_zero, zero_ne_one, ite_true, ite_false] <;>
          first | exact (CycleSpace.refl k).dist_eq ⟨ip⟩ ⟨ir⟩ | (congr 1; abel) }

/-- Every `DihedralDoubleSpace n` ($n \ge 1$) is $1$-homogeneous. -/
theorem DihedralDoubleSpace.isHomogeneousOfDegree_one :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    IsHomogeneousOfDegree (DihedralDoubleSpace n) 1 := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  rw [isHomogeneousOfDegree_one_iff]; rintro ⟨ip, bp⟩ ⟨ir, br⟩; by_cases hb : bp = br
  · subst hb; exact ⟨DihedralDoubleSpace.rot q hq_gt hq_sub (ir - ip),
      DihedralDoubleSpace.ext (add_sub_cancel ip ir) rfl⟩
  · refine ⟨DihedralDoubleSpace.reflFlip q hq_gt hq_sub (ip + ir), DihedralDoubleSpace.ext
      (by dsimp [DihedralDoubleSpace.reflFlip]; exact add_sub_cancel_left ip ir) ?_⟩
    dsimp [DihedralDoubleSpace.reflFlip]; fin_cases bp <;> fin_cases br <;> simp_all

private lemma dihedralDouble_singleton_cross (hq_inj : Function.Injective q)
    {p r : DihedralDoubleSpace n} (hpr : p.b ≠ r.b) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    dist p r ∈ singletonDistSet (DihedralDoubleSpace n) := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  have h1 := DihedralDoubleSpace.isHomogeneousOfDegree_one q hq_gt hq_sub
  rw [h1.mem_singletonDistSet_iff_existsUnique_at p]; refine ⟨r, rfl, fun y hy ↦ ?_⟩
  dsimp only at hy; rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.dist_eq] at hy
  rcases p with ⟨ip, bp⟩; rcases r with ⟨ir, br⟩; rcases y with ⟨iy, by_⟩
  have hyb : by_ ≠ bp := fun heq ↦ by
    dsimp only [DihedralDoubleSpace.distFun] at hy; simp only [heq, ite_true, hpr, ite_false] at hy
    have hle := cycleSpace_dist_le_half ip iy
    fin_cases bp <;> simp [Fin.isValue] at hy <;> linarith [hq_gt (ir - ip), hq_gt (ip - ir)]
  have hyr : by_ = br := by fin_cases bp <;> fin_cases br <;> fin_cases by_ <;> simp_all
  subst hyr; refine DihedralDoubleSpace.ext ?_ rfl
  dsimp only [DihedralDoubleSpace.distFun] at hy; simp only [hpr, ite_false] at hy
  fin_cases bp <;> fin_cases by_
  · exact absurd rfl hpr
  · simp only [Fin.zero_eta, Fin.isValue, ite_true] at hy
    simpa [sub_eq_add_neg] using congrArg (· + ip) (hq_inj hy)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false] at hy
    simpa [sub_sub_cancel] using congrArg (fun t ↦ ip - t) (hq_inj hy)
  · exact absurd rfl hpr

/-- Points in the same isosceles-generated component of `DihedralDoubleSpace n` lie in the same
copy. -/
theorem dihedralDouble_b_eq_of_isoGen (hq_inj : Function.Injective q)
    {p r : DihedralDoubleSpace n} :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    isoGenSetoid (DihedralDoubleSpace n) p r → p.b = r.b := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub; intro h; rw [isoGenSetoid_iff] at h
  induction h with
  | rel _ _ hab =>
    by_contra hne; obtain ⟨z, hzb, hdz⟩ := hab; exact hzb (IsSingletonDist.eq_of_dist_eq
      (dihedralDouble_singleton_cross q hq_gt hq_sub hq_inj hne) hdz.symm rfl)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- For $n \ne 2$, `isoGenSetoid` on `DihedralDoubleSpace n` coincides with copy equality. -/
theorem dihedralDouble_isoGen_iff (hq_inj : Function.Injective q) (hn : n ≠ 2)
    (p r : DihedralDoubleSpace n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    isoGenSetoid (DihedralDoubleSpace n) p r ↔ p.b = r.b := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  refine ⟨dihedralDouble_b_eq_of_isoGen q hq_gt hq_sub hq_inj, fun hb ↦ ?_⟩
  let layer : CycleSpace n → DihedralDoubleSpace n := fun x ↦ ⟨x.val, p.b⟩
  have hlayer : Isometry layer := Isometry.of_dist_eq fun x y ↦ by
    rw [DihedralDoubleSpace.dist_eq]; simp [DihedralDoubleSpace.distFun, layer]
  have hm := Isometry.isoGenSetoid_map hlayer
    ((isIsoscelesGenerated_iff_forall_rel.mp (CycleSpace.isIsoscelesGenerated hn)) ⟨p.i⟩ ⟨r.i⟩)
  exact (by simpa only [layer, show (⟨p.i, p.b⟩ : DihedralDoubleSpace n) = p from rfl,
    show (⟨r.i, p.b⟩ : DihedralDoubleSpace n) = r from DihedralDoubleSpace.ext rfl hb] using hm)

/-- For $n \ne 2$, `DihedralDoubleSpace n` has $2$ isosceles-generated components. -/
theorem DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid (hq_inj : Function.Injective q)
    (hn : n ≠ 2) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    ∀ [Fintype (Quotient (isoGenSetoid (DihedralDoubleSpace n)))],
      Fintype.card (Quotient (isoGenSetoid (DihedralDoubleSpace n))) = 2 := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub; intro _
  let e : Quotient (isoGenSetoid (DihedralDoubleSpace n)) ≃ Fin 2 :=
    ⟨Quotient.lift (fun p ↦ p.b) fun p r h ↦
      (dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj hn p r).mp h,
     fun b ↦ ⟦⟨0, b⟩⟧,
     Quotient.ind fun p ↦ Quotient.sound
       ((dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj hn ⟨0, p.b⟩ p).mpr rfl),
     fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- For $n = 2$, `DihedralDoubleSpace 2` is isosceles-free and has $4$ singleton
isosceles-generated components. -/
theorem DihedralDoubleSpace.fintype_card_quotient_isoGenSetoid_two
    {q₂ : Fin 2 → ℝ} (hq_gt₂ : ∀ k : Fin 2, ((2 / 2 : ℕ) : ℝ) < q₂ k)
    (hq_sub₂ : ∀ i j : Fin 2, |q₂ i - q₂ j| ≤ 1) (hq_inj₂ : Function.Injective q₂) :
    let _ := dihedralDoubleMetricSpace q₂ hq_gt₂ hq_sub₂
    ∀ [Fintype (Quotient (isoGenSetoid (DihedralDoubleSpace 2)))],
      Fintype.card (Quotient (isoGenSetoid (DihedralDoubleSpace 2))) = 4 := by
  dsimp only; let _ := dihedralDoubleMetricSpace q₂ hq_gt₂ hq_sub₂; intro _
  have hfree : IsIsoscelesFree (DihedralDoubleSpace 2) := ⟨fun {p r s} hd ↦ by
    by_cases hpr : p.b ≠ r.b
    · exact IsSingletonDist.eq_of_dist_eq
        (dihedralDouble_singleton_cross q₂ hq_gt₂ hq_sub₂ hq_inj₂ hpr) rfl hd.symm
    · have hbpr : p.b = r.b := not_ne_iff.mp hpr
      have hps : p.b = s.b := not_ne_iff.mp fun hne ↦ absurd (IsSingletonDist.eq_of_dist_eq
        (dihedralDouble_singleton_cross q₂ hq_gt₂ hq_sub₂ hq_inj₂ hne) rfl hd)
        (fun hsr ↦ hne (hbpr.trans (congrArg DihedralDoubleSpace.b hsr.symm)))
      have hbrs : r.b = s.b := hbpr.symm.trans hps
      rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.dist_eq] at hd
      dsimp only [DihedralDoubleSpace.distFun] at hd
      simp only [hbpr, hbrs, ite_true, CycleSpace.dist_eq] at hd
      exact DihedralDoubleSpace.ext ((by decide : ∀ a b c : Fin 2, min (Int.natAbs ((a : ℤ) - b))
        (2 - Int.natAbs ((a : ℤ) - b)) = min (Int.natAbs ((a : ℤ) - c))
        (2 - Int.natAbs ((a : ℤ) - c)) → b = c) p.i r.i s.i (Nat.cast_injective hd)) hbrs⟩
  have hsub := isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid.mp hfree
  rw [Fintype.card_congr (Equiv.mk Quotient.out (Quotient.mk _) Quotient.out_eq
    fun p ↦ hsub ⟦p⟧ (EquivClass.out_mem _ ⟦p⟧) rfl), card_dihedralDoubleSpace]

/-- Every `DihedralDoubleSpace n` ($n \ge 1$) with injective `q` is uniquely $1$-homogeneous. -/
theorem DihedralDoubleSpace.isUniquelyHomogeneousOfDegree_one (hq_inj : Function.Injective q) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    IsUniquelyHomogeneousOfDegree (DihedralDoubleSpace n) 1 := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  have _ : Nontrivial (Quotient (isoGenSetoid (DihedralDoubleSpace n))) :=
    ⟨⟨⟦⟨0, 0⟩⟧, ⟦⟨0, 1⟩⟧, fun h ↦ absurd
      (dihedralDouble_b_eq_of_isoGen q hq_gt hq_sub hq_inj (Quotient.eq.mp h))
      (show (0 : Fin 2) ≠ 1 by decide)⟩⟩
  exact isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen
    (DihedralDoubleSpace.isHomogeneousOfDegree_one q hq_gt hq_sub)

/-- For $n \ne 2$, `autFixSubgroup (isoGenSetoid (DihedralDoubleSpace n))` has cardinality $n$. -/
theorem DihedralDoubleSpace.natCard_autFixSubgroup (hq_inj : Function.Injective q) (hn : n ≠ 2) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    Nat.card (autFixSubgroup (isoGenSetoid (DihedralDoubleSpace n))) = n := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  have hu := DihedralDoubleSpace.isUniquelyHomogeneousOfDegree_one q hq_gt hq_sub hq_inj
  rw [Nat.card_congr (Equiv.mk
    (fun F : autFixSubgroup (isoGenSetoid (DihedralDoubleSpace n)) ↦ (F.1 ⟨0, 0⟩).i)
    (fun k ↦ ⟨DihedralDoubleSpace.rot q hq_gt hq_sub k, mem_autFixSubgroup.mpr fun _ ↦
      (dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj hn _ _).mpr rfl⟩)
    (fun F ↦ by
      have hb := (dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj hn
        (F.1 ⟨0, 0⟩) ⟨0, 0⟩).mp ((mem_autFixSubgroup.mp F.2) ⟨0, 0⟩)
      obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu ⟨0, 0⟩ (F.1 ⟨0, 0⟩)
      exact Subtype.ext ((huniq _ (DihedralDoubleSpace.ext (zero_add _) hb.symm)).trans
        (huniq F.1 rfl).symm))
    (fun k ↦ zero_add k)), Nat.card_fin]

/-- For $n \ge 3$, `componentRestrictHom` for `DihedralDoubleSpace n` is not surjective. -/
theorem DihedralDoubleSpace.not_surjective_componentRestrictHom (hq_inj : Function.Injective q)
    (hn : 3 ≤ n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    ∀ c : Quotient (isoGenSetoid (DihedralDoubleSpace n)),
      ¬ Function.Surjective
        (componentRestrictHom (isInvariantSetoid_isoGenSetoid (DihedralDoubleSpace n)) c) := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  intro c hsurj; have hne2 : n ≠ 2 := by omega
  have hu := DihedralDoubleSpace.isUniquelyHomogeneousOfDegree_one q hq_gt hq_sub hq_inj
  let b₀ := c.out.b
  have hmem : ∀ i : Fin n, (⟨i, b₀⟩ : DihedralDoubleSpace n) ∈ EquivClass (isoGenSetoid _) c :=
    fun i ↦ (mem_equivClass.mpr (Quotient.sound ((dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj
      hne2 ⟨i, b₀⟩ c.out).mpr rfl))).trans (Quotient.out_eq c)
  have hb_eq : ∀ p : EquivClass (isoGenSetoid (DihedralDoubleSpace n)) c, p.1.b = b₀ := fun p ↦
    (dihedralDouble_isoGen_iff q hq_gt hq_sub hq_inj hne2 p.1 c.out).mp
      (EquivClass.eq_of_mem p.2 (EquivClass.out_mem _ c))
  let hinv : ∀ p : EquivClass (isoGenSetoid (DihedralDoubleSpace n)) c,
      ⟨⟨-(-p.1.i), b₀⟩, hmem _⟩ = p := fun p ↦
    Subtype.ext (DihedralDoubleSpace.ext (neg_neg p.1.i) (hb_eq p).symm)
  let r₀ : EquivClass (isoGenSetoid (DihedralDoubleSpace n)) c ≃ᵢ
      EquivClass (isoGenSetoid (DihedralDoubleSpace n)) c :=
    ⟨⟨fun p ↦ ⟨⟨-p.1.i, b₀⟩, hmem (-p.1.i)⟩, fun p ↦ ⟨⟨-p.1.i, b₀⟩, hmem (-p.1.i)⟩, hinv, hinv⟩,
      Isometry.of_dist_eq fun p s ↦ by
        change dist (⟨-p.1.i, b₀⟩ : DihedralDoubleSpace n) ⟨-s.1.i, b₀⟩ = dist p.1 s.1
        rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.dist_eq]
        dsimp only [DihedralDoubleSpace.distFun]; simp only [hb_eq p, hb_eq s, ite_true]
        simpa only [CycleSpace.refl_apply, zero_sub] using
          (CycleSpace.refl (0 : Fin n)).dist_eq ⟨p.1.i⟩ ⟨s.1.i⟩⟩
  obtain ⟨⟨F, _⟩, hFr⟩ := hsurj r₀
  have hF0 : F ⟨0, b₀⟩ = ⟨0, b₀⟩ := by
    simpa [r₀] using congrArg Subtype.val (DFunLike.congr_fun hFr ⟨⟨0, b₀⟩, hmem 0⟩)
  obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu ⟨0, b₀⟩ ⟨0, b₀⟩
  have hF1 : F ⟨1, b₀⟩ = ⟨-1, b₀⟩ := by
    simpa [r₀] using congrArg Subtype.val (DFunLike.congr_fun hFr ⟨⟨1, b₀⟩, hmem 1⟩)
  rw [(huniq F hF0).trans (huniq 1 rfl).symm, IsometryEquiv.coe_one, id_eq] at hF1
  have hneg := congrArg (fun u : DihedralDoubleSpace n ↦ u.i.val) hF1
  change 1 % n = (n - 1 % n) % n at hneg
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hneg; omega

/-- For $n \ge 3$, `DihedralDoubleSpace n` is not a Boolean metric space. -/
theorem DihedralDoubleSpace.not_isBooleanMetricSpace (hn : 3 ≤ n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    ¬ IsBooleanMetricSpace (DihedralDoubleSpace n) := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub; intro hB
  have h20 := congrArg (fun u : DihedralDoubleSpace n ↦ u.i.val)
    (DFunLike.congr_fun (hB.isBooleanGroup.mul_self_eq_one
      (DihedralDoubleSpace.rot q hq_gt hq_sub 1)) ⟨0, 0⟩)
  change ((0 + 1 + 1 : Fin n)).val = (0 : Fin n).val at h20
  simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at h20

/-- For $n \ge 3$, `DihedralDoubleSpace n` with injective `q` is not $\mathbb{Z}_2$-normable. -/
theorem DihedralDoubleSpace.not_isZ2Normable (hq_inj : Function.Injective q) (hn : 3 ≤ n) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    ¬ IsZ2Normable (DihedralDoubleSpace n) := by
  dsimp only; let _ := dihedralDoubleMetricSpace q hq_gt hq_sub; intro hZ
  exact DihedralDoubleSpace.not_isBooleanMetricSpace q hq_gt hq_sub hn
    ((isBooleanMetricSpace_iff_isZ2Normable_and_isUniquelyHomogeneousOfDegree_one _).mpr
      ⟨hZ, DihedralDoubleSpace.isUniquelyHomogeneousOfDegree_one q hq_gt hq_sub hq_inj⟩)

end DihedralDoubleProperties

end DihedralDoubleExample

end Papers.arxiv_2305_03163
