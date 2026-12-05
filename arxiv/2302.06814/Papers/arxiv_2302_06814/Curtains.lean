module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.Defs
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.RingTheory.MvPolynomial.Lazard.Lift

/-!
# Curtains and Lazard Delineation Isolation (Section 3.4)

Formalization of Section 3.4 (`sec:Curtains`, `main.tex:294-330`) of Davenport–Tonks–Uncu
(`arXiv:2302.06814`).

## Main results

- **Definition 2 characterization** (`main.tex:299-305`): `isCurtain_iff_eq_preimage_init`
  proves that `C ⊆ ℝ^{n+1}` is a curtain iff it is a union of fibers of `Fin.init : ℝ^{n+1} → ℝⁿ`.
- **Definition 3 characterizations** (`main.tex:307-312`):
  `hasCurtainAt_iff_subset_nullificationLocus`, `mem_nullificationLocus_iff_map_eq_zero`, and
  `mem_nullificationLocus_iff_lazardExponent_ne_zero`.
- **Definition 4 trichotomy and witnesses** (`def:implicit_explicit`, `main.tex:317-322`):
  `curtain_trichotomy` partitions nonempty curtains into explicit, implicit, and mixed, with
  concrete non-degenerate witnesses (`explicitCurtain_witness`, `implicitPointCurtain_witness`,
  `mixedCurtain_witness`).
- **Lazard delineation & point-curtain isolation**: on any connected cell carrying a
  `LazardDelineation`, nullification is constant (`lazardDelineation_curtain_or_disjoint`), so
  under `OnlyPointCurtains` every nullified connected cell is a singleton
  (`subsingleton_of_onlyPointCurtains_of_lazardDelineation`).
-/

public section

open MvPolynomial Set

namespace Papers.arxiv_2302_06814

/-! ### Curtain characterizations (Definitions 2–4, `main.tex:299-322`) -/

/-- **Definition 2 characterization (`main.tex:305`)**: `C ⊆ ℝ^{n+1}` is a curtain if and only
if it is a union of fibers of the projection `Fin.init : ℝ^{n+1} → ℝⁿ`. -/
theorem isCurtain_iff_eq_preimage_init {n : ℕ} (C : Set (Fin (n + 1) → ℝ)) :
    IsCurtain C ↔ ∃ S : Set (Fin n → ℝ), C = Fin.init ⁻¹' S := by
  rw [isCurtain_iff]
  constructor
  · intro hC
    refine ⟨Fin.init '' C, Set.ext fun z ↦ ⟨fun hz ↦ ⟨z, hz, rfl⟩, ?_⟩⟩
    rintro ⟨w, hw, hinit⟩
    have hsnoc_w : Fin.snoc (Fin.init w) (w (Fin.last n)) = w := Fin.snoc_init_self w
    have hsnoc_z : Fin.snoc (Fin.init z) (z (Fin.last n)) = z := Fin.snoc_init_self z
    rw [← hsnoc_z, ← hinit]
    exact hC (Fin.init w) (w (Fin.last n)) (z (Fin.last n)) (hsnoc_w.symm ▸ hw)
  · rintro ⟨S, rfl⟩ x x_last y hx
    simpa [Set.mem_preimage, Fin.init_snoc] using hx

/-- `f` has a curtain at `S` iff `S` is a subset of `nullificationLocus f`. -/
theorem hasCurtainAt_iff_subset_nullificationLocus {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) :
    HasCurtainAt f S ↔ S ⊆ nullificationLocus f := by
  rw [hasCurtainAt_iff]
  constructor
  · intro h α hα
    exact (mem_nullificationLocus f α).mpr (h α hα)
  · intro h α hα
    exact (mem_nullificationLocus f α).mp (h hα)

/-- The cylinder `Fin.init ⁻¹' S` over any curtain foot `S` of `f` is a curtain contained in
the hypersurface `zeroSet f`. -/
theorem isCurtain_preimage_init_subset_zeroSet {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)} (hS : HasCurtainAt f S) :
    IsCurtain (Fin.init ⁻¹' S) ∧ Fin.init ⁻¹' S ⊆ zeroSet f := by
  refine ⟨(isCurtain_iff_eq_preimage_init _).mpr ⟨S, rfl⟩, fun z hz ↦ ?_⟩
  rw [mem_zeroSet, ← Fin.snoc_init_self z]
  exact (hasCurtainAt_iff f S).mp hS (Fin.init z) hz (z (Fin.last n))

/-- A point `α ∈ ℝⁿ` lies in `nullificationLocus f` iff the univariate fiber polynomial
`f(α, ·) ∈ ℝ[X]` is identically zero. -/
theorem mem_nullificationLocus_iff_map_eq_zero {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) :
    α ∈ nullificationLocus f ↔ (lastVarEquiv n f).map (MvPolynomial.eval α) = 0 := by
  rw [mem_nullificationLocus]
  constructor
  · intro h
    apply Polynomial.funext
    intro y
    rw [Polynomial.eval_zero, eval_map_lastVarEquiv]
    exact h y
  · intro h y
    rw [← eval_map_lastVarEquiv, h, Polynomial.eval_zero]

/-- Equivalently, `α ∈ nullificationLocus f` iff every `x_{n+1}`-coefficient of `f` vanishes
at `α`. -/
theorem mem_nullificationLocus_iff_forall_coeff_eval_zero {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) :
    α ∈ nullificationLocus f ↔
      ∀ k : ℕ, MvPolynomial.eval α ((lastVarEquiv n f).coeff k) = 0 := by
  rw [mem_nullificationLocus_iff_map_eq_zero]
  constructor
  · intro h k
    have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff k) h
    simpa [Polynomial.coeff_map] using hc
  · intro h
    ext k
    simp [Polynomial.coeff_map, h k]

/-- Every explicit curtain of `f` is a curtain of `f` (`def:implicit_explicit`,
`main.tex:317-319`). -/
theorem IsExplicitCurtain.hasCurtainAt {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    {S : Set (Fin n → ℝ)} (h : IsExplicitCurtain f S) : HasCurtainAt f S := by
  rw [isExplicitCurtain_iff] at h
  obtain ⟨_, g, q, rfl, rfl⟩ := h
  rw [hasCurtainAt_iff]
  intro α hα y
  have hg : MvPolynomial.eval α g = 0 := (mem_zeroSet g α).mp hα
  simp [hg]

/-- Every explicit curtain contains itself as an explicit curtain. -/
theorem IsExplicitCurtain.containsExplicitCurtain {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    {S : Set (Fin n → ℝ)} (h : IsExplicitCurtain f S) : ContainsExplicitCurtain f S :=
  (containsExplicitCurtain_iff f S).mpr ⟨S, subset_rfl, h⟩

/-- **Definition 4 trichotomy (`def:implicit_explicit`, `main.tex:317-322`)**:
Every nonempty curtain `S` of `f` is classified into one of three mutually exclusive types:
explicit, implicit, or mixed. -/
theorem curtain_trichotomy {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hC : HasCurtainAt f S) :
    IsExplicitCurtain f S ∨ IsImplicitCurtain f S ∨ IsMixedCurtain f S := by
  classical
  by_cases hexp : IsExplicitCurtain f S
  · exact Or.inl hexp
  · by_cases hcont : ContainsExplicitCurtain f S
    · exact Or.inr (Or.inr ((isMixedCurtain_iff f S).mpr ⟨hC, hcont, hexp⟩))
    · exact Or.inr (Or.inl ((isImplicitCurtain_iff f S).mpr ⟨hne, hC, hcont⟩))

/-- Mutual exclusivity of explicit, implicit, and mixed curtains. -/
theorem curtain_types_pairwise_disjoint {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    ¬ (IsExplicitCurtain f S ∧ IsImplicitCurtain f S) ∧
    ¬ (IsExplicitCurtain f S ∧ IsMixedCurtain f S) ∧
    ¬ (IsImplicitCurtain f S ∧ IsMixedCurtain f S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact ((isImplicitCurtain_iff f S).mp h2).2.2 h1.containsExplicitCurtain
  · rintro ⟨h1, h2⟩
    exact ((isMixedCurtain_iff f S).mp h2).2.2 h1
  · rintro ⟨h1, h2⟩
    exact ((isImplicitCurtain_iff f S).mp h1).2.2 ((isMixedCurtain_iff f S).mp h2).2.1

/-! ### Non-degenerate witnesses for explicit, implicit, and mixed curtains -/

/-- The canonical implicit point-curtain polynomial `f(x, y, z) = x · z + y` in `ℝ[x, y, z]`. -/
noncomputable def pointCurtainPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1

private lemma prime_X_zero_fin2 :
    Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
  let e := (MvPolynomial.finSuccEquiv ℝ 1).toMulEquiv
  have h0 : e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  rw [← MulEquiv.prime_iff e, h0]
  exact Polynomial.prime_X

/-- The nullification locus of `x · z + y` is the singleton `{(0, 0)}`. -/
theorem nullificationLocus_pointCurtainPoly :
    nullificationLocus pointCurtainPoly = {(0 : Fin 2 → ℝ)} := by
  ext α
  rw [mem_nullificationLocus, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [pointCurtainPoly, map_add, map_mul, MvPolynomial.eval_X] at h0 h1
    have h00 : Fin.snoc (α := fun _ ↦ ℝ) α 0 0 = α 0 := by simp [Fin.snoc]
    have h01 : Fin.snoc (α := fun _ ↦ ℝ) α 0 1 = α 1 := by simp [Fin.snoc]
    have h02 : Fin.snoc (α := fun _ ↦ ℝ) α 0 2 = 0 := by simp [Fin.snoc]
    have h10 : Fin.snoc (α := fun _ ↦ ℝ) α 1 0 = α 0 := by simp [Fin.snoc]
    have h11 : Fin.snoc (α := fun _ ↦ ℝ) α 1 1 = α 1 := by simp [Fin.snoc]
    have h12 : Fin.snoc (α := fun _ ↦ ℝ) α 1 2 = 1 := by simp [Fin.snoc]
    rw [h00, h01, h02] at h0
    rw [h10, h11, h12] at h1
    ext i
    fin_cases i
    · change α 0 = 0; linarith
    · change α 1 = 0; linarith
  · rintro rfl y
    simp only [pointCurtainPoly, map_add, map_mul, MvPolynomial.eval_X]
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) y 0 = 0 := by simp [Fin.snoc]
    have h1 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) y 1 = 0 := by simp [Fin.snoc]
    rw [h0, h1]
    ring

/-- Evaluation formula for `pointCurtainPoly`. -/
@[simp] theorem eval_pointCurtainPoly (p : Fin 3 → ℝ) :
    MvPolynomial.eval p pointCurtainPoly = p 0 * p 2 + p 1 := by
  simp [pointCurtainPoly]

/-- Univariate form of `pointCurtainPoly` in its last variable: `x · Z + y`. -/
theorem lastVarEquiv_pointCurtainPoly :
    lastVarEquiv 2 pointCurtainPoly =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) := by
  have i0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have i1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have i2 : (2 : Fin 3) = Fin.last 2 := rfl
  dsimp only [pointCurtainPoly]
  rw [map_add, map_mul, i0, i1, i2, lastVarEquiv_X_castSucc, lastVarEquiv_X_castSucc,
    lastVarEquiv_X_last]

/-- Every base factor `g ∈ ℝ[x, y]` dividing `x · z + y` must be a nonzero constant (no
explicit curtain exists). -/
theorem pointCurtainPoly_no_nonunit_base_factor (g : MvPolynomial (Fin 2) ℝ)
    (h : MvPolynomial (Fin 3) ℝ) (hfac : pointCurtainPoly = liftBasePoly g * h) :
    IsUnit g := by
  have h1 : lastVarEquiv 2 pointCurtainPoly =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) :=
    lastVarEquiv_pointCurtainPoly
  have h2 : lastVarEquiv 2 pointCurtainPoly = Polynomial.C g * lastVarEquiv 2 h := by
    rw [hfac, map_mul, lastVarEquiv_liftBasePoly]
  have heq : Polynomial.C g * lastVarEquiv 2 h =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) :=
    h2.symm.trans h1
  have hdvd0 : g ∣ MvPolynomial.X (0 : Fin 2) := by
    refine ⟨(lastVarEquiv 2 h).coeff 1, ?_⟩
    have hc := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℝ) ↦ p.coeff 1) heq
    simpa [Polynomial.coeff_C_mul] using hc.symm
  have hdvd1 : g ∣ MvPolynomial.X (1 : Fin 2) := by
    refine ⟨(lastVarEquiv 2 h).coeff 0, ?_⟩
    have hc := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℝ) ↦ p.coeff 0) heq
    simpa [Polynomial.coeff_C_mul] using hc.symm
  obtain ⟨q1, hq1⟩ := hdvd1
  have hX0_irr : Irreducible (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) :=
    prime_X_zero_fin2.irreducible
  rcases hX0_irr.dvd_iff.mp hdvd0 with hu | hassoc
  · exact hu
  · exfalso
    obtain ⟨u, hu⟩ := hassoc
    have hX0_dvd_X1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∣
        MvPolynomial.X (1 : Fin 2) := by
      refine ⟨(u : MvPolynomial (Fin 2) ℝ) * q1, ?_⟩
      calc MvPolynomial.X (1 : Fin 2) = g * q1 := hq1
        _ = (MvPolynomial.X 0 * (u : MvPolynomial (Fin 2) ℝ)) * q1 := by rw [← hu]
        _ = MvPolynomial.X 0 * ((u : MvPolynomial (Fin 2) ℝ) * q1) := by ring
    obtain ⟨w, hw⟩ := hX0_dvd_X1
    have hev := congr_arg (MvPolynomial.eval ![0, (1 : ℝ)]) hw
    simp at hev

/-- **Witness 1 (Implicit point-curtain & `OnlyPointCurtains`)**:
`f(x, y, z) = x · z + y` has an implicit, isolated point-curtain at `(0, 0)` and satisfies
`OnlyPointCurtains`. -/
theorem implicitPointCurtain_witness :
    IsImplicitCurtain pointCurtainPoly {(0 : Fin 2 → ℝ)} ∧
    HasIsolatedPointCurtainAt pointCurtainPoly 0 ∧
    OnlyPointCurtains pointCurtainPoly := by
  have hcurt : HasCurtainAt pointCurtainPoly {(0 : Fin 2 → ℝ)} := by
    rw [hasCurtainAt_iff_subset_nullificationLocus, nullificationLocus_pointCurtainPoly]
  have himp : IsImplicitCurtain pointCurtainPoly {(0 : Fin 2 → ℝ)} := by
    rw [isImplicitCurtain_iff]
    refine ⟨Set.singleton_nonempty _, hcurt, ?_⟩
    rw [containsExplicitCurtain_iff]
    rintro ⟨T, -, hT⟩
    rw [isExplicitCurtain_iff] at hT
    obtain ⟨⟨α, hα⟩, g, h, hfac, rfl⟩ := hT
    have hu : IsUnit g := pointCurtainPoly_no_nonunit_base_factor g h hfac
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hzero : MvPolynomial.eval α (MvPolynomial.C c) = 0 := (mem_zeroSet _ α).mp hα
    simp only [MvPolynomial.eval_C] at hzero
    exact hc.ne_zero hzero
  have honly : OnlyPointCurtains pointCurtainPoly := by
    rw [onlyPointCurtains_iff]
    intro S _ hS
    rw [hasCurtainAt_iff_subset_nullificationLocus, nullificationLocus_pointCurtainPoly] at hS
    exact Set.subsingleton_singleton.anti hS
  refine ⟨himp, ?_, honly⟩
  rw [hasIsolatedPointCurtainAt_iff]
  have hpt : HasPointCurtainAt pointCurtainPoly 0 := by
    rw [hasPointCurtainAt_iff]
    exact (hasCurtainAt_iff _ _).mp hcurt 0 rfl
  refine ⟨hpt, fun S _ _ hS ↦ ?_⟩
  rw [hasCurtainAt_iff_subset_nullificationLocus, nullificationLocus_pointCurtainPoly] at hS
  exact hS

/-- **Witness 2 (Explicit curtain)**: `f(x, y, z) = x · (z² + 1)` has an explicit curtain with
foot `{α | α 0 = 0}`. -/
theorem explicitCurtain_witness :
    let f : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 * (MvPolynomial.X 2 ^ 2 + 1)
    IsExplicitCurtain f (zeroSet (MvPolynomial.X (0 : Fin 2))) := by
  intro f
  rw [isExplicitCurtain_iff]
  refine ⟨⟨0, by simp⟩, MvPolynomial.X 0, MvPolynomial.X 2 ^ 2 + 1, ?_, rfl⟩
  have h0 : liftBasePoly (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X (0 : Fin 3) :=
    liftBasePoly_X (0 : Fin 2)
  rw [h0]

/-- **Witness 3 (Mixed curtain)**: `f(x, y, z) = (x - 1) · (x · z + y)` has a mixed curtain
with foot `S = {α | α 0 = 1} ∪ {(0, 0)}`, containing the explicit curtain `{α | α 0 = 1}`
while also having the implicit point-curtain at `(0, 0)`. -/
theorem mixedCurtain_witness :
    let f : MvPolynomial (Fin 3) ℝ :=
      (MvPolynomial.X 0 - 1) * pointCurtainPoly
    let S : Set (Fin 2 → ℝ) := zeroSet (MvPolynomial.X (0 : Fin 2) - 1) ∪ {0}
    IsMixedCurtain f S := by
  intro f S
  have hlift : liftBasePoly (MvPolynomial.X (0 : Fin 2) - 1) = MvPolynomial.X (0 : Fin 3) - 1 := by
    rw [liftBasePoly_sub, liftBasePoly_X, liftBasePoly_one]
    rfl
  have hcurt : HasCurtainAt f S := by
    rw [hasCurtainAt_iff]
    rintro α (hα | rfl) y
    · have h1 : MvPolynomial.eval α (MvPolynomial.X (0 : Fin 2) - 1) = 0 :=
        (mem_zeroSet _ α).mp hα
      have h2 : MvPolynomial.eval (Fin.snoc α y) (MvPolynomial.X (0 : Fin 3) - 1) = 0 := by
        rw [← hlift, eval_liftBasePoly_snoc, h1]
      simp [f, h2]
    · have hpc : MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) pointCurtainPoly = 0 := by
        have h := implicitPointCurtain_witness.2.1
        rw [hasIsolatedPointCurtainAt_iff, hasPointCurtainAt_iff] at h
        exact h.1 y
      simp [f, hpc]
  have hcont : ContainsExplicitCurtain f S := by
    rw [containsExplicitCurtain_iff]
    refine ⟨zeroSet (MvPolynomial.X (0 : Fin 2) - 1), Set.subset_union_left, ?_⟩
    rw [isExplicitCurtain_iff]
    refine ⟨⟨![1, 0], by simp⟩, MvPolynomial.X 0 - 1, pointCurtainPoly, ?_, rfl⟩
    rw [hlift]
  have hnotexp : ¬ IsExplicitCurtain f S := by
    rw [isExplicitCurtain_iff]
    rintro ⟨-, g, h, hfac, hzero⟩
    have hX01 : lastVarEquiv 2 (MvPolynomial.X (0 : Fin 3) - 1) =
        Polynomial.C (MvPolynomial.X (0 : Fin 2) - 1) := by
      rw [← hlift, lastVarEquiv_liftBasePoly]
    have hpc : lastVarEquiv 2 pointCurtainPoly =
        Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1) :=
      lastVarEquiv_pointCurtainPoly
    have heq : Polynomial.C g * lastVarEquiv 2 h =
        Polynomial.C ((MvPolynomial.X (0 : Fin 2) - 1) * MvPolynomial.X 0) * Polynomial.X +
          Polynomial.C ((MvPolynomial.X (0 : Fin 2) - 1) * MvPolynomial.X 1) := by
      rw [← lastVarEquiv_liftBasePoly g, ← map_mul, ← hfac]
      dsimp only [f]
      rw [map_mul, hX01, hpc, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    have hdvd0 : g ∣ (MvPolynomial.X (0 : Fin 2) - 1) * MvPolynomial.X 0 := by
      refine ⟨(lastVarEquiv 2 h).coeff 1, ?_⟩
      have hc := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℝ) ↦ p.coeff 1) heq
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, add_zero] at hc
      exact hc.symm
    have hdvd1 : g ∣ (MvPolynomial.X (0 : Fin 2) - 1) * MvPolynomial.X 1 := by
      refine ⟨(lastVarEquiv 2 h).coeff 0, ?_⟩
      have hc := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℝ) ↦ p.coeff 0) heq
      simpa [Polynomial.coeff_C_mul] using hc.symm
    have hg00 : MvPolynomial.eval (0 : Fin 2 → ℝ) g = 0 := by
      have h0mem : (0 : Fin 2 → ℝ) ∈ zeroSet g := by
        rw [hzero]
        exact Or.inr rfl
      exact (mem_zeroSet g 0).mp h0mem
    obtain ⟨q0, hq0⟩ := hdvd0
    obtain ⟨q1, hq1⟩ := hdvd1
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq0
      have hev := congr_arg (MvPolynomial.eval ![(2 : ℝ), 0]) hq0
      norm_num at hev
    have hcross : q0 * MvPolynomial.X (1 : Fin 2) = q1 * MvPolynomial.X (0 : Fin 2) := by
      apply mul_left_cancel₀ hg_ne
      calc g * (q0 * MvPolynomial.X 1) = (g * q0) * MvPolynomial.X 1 := by ring
        _ = ((MvPolynomial.X 0 - 1) * MvPolynomial.X 0) * MvPolynomial.X 1 := by rw [← hq0]
        _ = ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1) * MvPolynomial.X 0 := by ring
        _ = (g * q1) * MvPolynomial.X 0 := by rw [hq1]
        _ = g * (q1 * MvPolynomial.X 0) := by ring
    have hX0_prime : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) :=
      prime_X_zero_fin2
    have hX0_dvd : MvPolynomial.X (0 : Fin 2) ∣ q0 * MvPolynomial.X (1 : Fin 2) :=
      ⟨q1, by rw [hcross, mul_comm]⟩
    have hX0_dvd_q0 : MvPolynomial.X (0 : Fin 2) ∣ q0 := by
      rcases hX0_prime.dvd_or_dvd hX0_dvd with h | h
      · exact h
      · exfalso
        obtain ⟨w, hw⟩ := h
        have hev := congr_arg (MvPolynomial.eval ![0, (1 : ℝ)]) hw
        simp at hev
    obtain ⟨r, rfl⟩ := hX0_dvd_q0
    have hgdvd : MvPolynomial.X (0 : Fin 2) - 1 = g * r := by
      apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2))
      calc (MvPolynomial.X 0 - 1) * MvPolynomial.X 0 = g * (MvPolynomial.X 0 * r) := hq0
        _ = (g * r) * MvPolynomial.X 0 := by ring
    have hev0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℝ)) hgdvd
    rw [map_sub, MvPolynomial.eval_X, map_one, Pi.zero_apply, zero_sub, map_mul, hg00,
      zero_mul] at hev0
    norm_num at hev0
  exact (isMixedCurtain_iff f S).mpr ⟨hcurt, hcont, hnotexp⟩

/-! ### Curtains and Lazard delineation -/

/-- A nonzero polynomial `f` nullifies at `α` iff the Lazard base exponent of `f` at `α` is
nonzero. -/
theorem mem_nullificationLocus_iff_lazardExponent_ne_zero {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (hf : f ≠ 0) (α : Fin n → ℝ) :
    α ∈ nullificationLocus f ↔
      (MvPolynomial.optionEquivRight ℝ (Fin n)
        (MvPolynomial.rename finSuccEquivLast f)).lazardExponent (Polynomial.C ∘ α) ≠ 0 := by
  have hg : MvPolynomial.optionEquivRight ℝ (Fin n)
      (MvPolynomial.rename finSuccEquivLast f) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.optionEquivRight ℝ (Fin n)).injective).2
      ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ finSuccEquivLast.injective)).2 hf)
  rw [mem_nullificationLocus_iff_map_eq_zero, lastVarEquiv_eq,
    ← MvPolynomial.eval_optionEquivRight,
    ← not_ne_iff, ← MvPolynomial.lazardExponent_eq_zero_iff hg]

/-- Over a set `S` carrying a `LazardDelineation` of `f`, nullification is all-or-nothing:
either `f` has a curtain on all of `S`, or `S` is completely disjoint from
`nullificationLocus f`. -/
theorem lazardDelineation_curtain_or_disjoint {n : ℕ} {ι : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : TauCeti.LazardDelineation F S) (k : ι) :
    HasCurtainAt (F k) S ∨ Disjoint S (nullificationLocus (F k)) := by
  by_cases hf : F k = 0
  · left
    rw [hasCurtainAt_iff]
    intro α _ y
    simp [hf]
  · by_cases hexp : D.exponent k = 0
    · right
      rw [Set.disjoint_left]
      intro α hα hnull
      rw [mem_nullificationLocus_iff_lazardExponent_ne_zero hf α] at hnull
      exact hnull ((D.lazardExponent_eq k ⟨α, hα⟩).trans hexp)
    · left
      rw [hasCurtainAt_iff_subset_nullificationLocus]
      intro α hα
      rw [mem_nullificationLocus_iff_lazardExponent_ne_zero hf α,
        D.lazardExponent_eq k ⟨α, hα⟩]
      exact hexp

/-- If `f` has only point-curtains and `S` is connected with a `LazardDelineation` of `{f}`,
then either `S` is disjoint from `nullificationLocus f` or `S` is a singleton `{α}` where
`f` has a point-curtain. -/
theorem subsingleton_of_onlyPointCurtains_of_lazardDelineation {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hconn : IsConnected S) (honly : OnlyPointCurtains f)
    (D : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S) :
    Disjoint S (nullificationLocus f) ∨ ∃ α : Fin n → ℝ, S = {α} ∧ HasPointCurtainAt f α := by
  rcases lazardDelineation_curtain_or_disjoint D () with hcurt | hdisj
  · right
    have hsub : S.Subsingleton := (onlyPointCurtains_iff f).mp honly S hconn hcurt
    obtain ⟨α, hα⟩ := hconn.nonempty
    have hSeq : S = {α} := hsub.eq_singleton_of_mem hα
    have hpt : HasPointCurtainAt f α := by
      rw [hasPointCurtainAt_iff]
      exact (hasCurtainAt_iff f S).mp hcurt α hα
    exact ⟨α, hSeq, hpt⟩
  · exact Or.inl hdisj

/-- Local point-curtain isolation: if `α ∈ S` is an isolated point-curtain of `f` and `S` is
connected with a `LazardDelineation` of `{f}`, then `S = {α}`. -/
theorem eq_singleton_of_hasIsolatedPointCurtainAt {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)} {α : Fin n → ℝ}
    (hconn : IsConnected S) (hα : α ∈ S) (hiso : HasIsolatedPointCurtainAt f α)
    (D : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S) :
    S = {α} := by
  rcases lazardDelineation_curtain_or_disjoint D () with hcurt | hdisj
  · have hsub := ((hasIsolatedPointCurtainAt_iff f α).mp hiso).2 S hconn hα hcurt
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hα)
  · exfalso
    have hmem : α ∈ nullificationLocus f := by
      rw [mem_nullificationLocus, ← hasPointCurtainAt_iff]
      exact ((hasIsolatedPointCurtainAt_iff f α).mp hiso).1
    exact Set.disjoint_left.mp hdisj hα hmem

end Papers.arxiv_2302_06814
