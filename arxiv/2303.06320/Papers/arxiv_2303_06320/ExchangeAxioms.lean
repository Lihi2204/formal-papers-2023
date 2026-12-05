module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.Bisubmodular

/-!
# Exchange Axioms, Directional Violation, and Line 270 Polyhedron Witnesses

Formalization of the jump-system and BS-convexity exchange axioms `(J-EXC)`, `(Δ-EXC)`, and
`(BS-EXC)`, the directional violation function `v` (Lemma 5), and concrete counterexamples for the
ambient-domain typo on line 270 of Yuni Iwamasa, *Characterizations of the set of integer points in
an integral bisubmodular polyhedron* (`arXiv:2303.06320v1`, Sections 2 and 3):

1. **Line 270 counterexample witnesses**: `unitIntervalBisubFun` and `unitSimplexBisubFun` showing
   that restricting `P(f)` to `V → ℤ` breaks convexity and positive-ray tangent-cone
   characterization.
2. **Jump systems and `{0, 2}` counterexample**: `HasJumpExchange` (equivalent to
   `Combinatorics.IsJumpSystem`), together with `pairZeroTwo = {0, 2}` showing that a jump system
   need not be hole-free or BS-convex.
3. **Delta-exchange, delta-matroids, and `(BS-EXC)`**: `HasDeltaExchange`, `IsDeltaMatroid`,
   `HasBSExchange`, and the implication `HasBSExchange.hasDeltaExchange`.
4. **Directional violation (`dirViolation`)**: strict subadditivity under opposite
   nonzero signs (`dirViolation_add_lt_of_exists_mul_neg`) and additivity under aligned signs
   (`dirViolation_add_eq_of_forall_mul_nonneg`).

## Main declarations

- `Papers.arxiv_2303_06320.unitIntervalBisubFun`,
  `Papers.arxiv_2303_06320.not_convex_intBisubmodularPolyhedron_inter_intPoints_unit`,
  `Papers.arxiv_2303_06320.unitSimplexBisubFun`,
  `Papers.arxiv_2303_06320.not_exists_pos_ray_intPoints_unitSimplex`.
- `Papers.arxiv_2303_06320.HasJumpExchange`,
  `Papers.arxiv_2303_06320.hasJumpExchange_iff_isJumpSystem`,
  `Papers.arxiv_2303_06320.pairZeroTwo`,
  `Papers.arxiv_2303_06320.not_isHoleFree_pairZeroTwo`.
- `Papers.arxiv_2303_06320.HasDeltaExchange`, `Papers.arxiv_2303_06320.IsDeltaMatroid`,
  `Papers.arxiv_2303_06320.HasBSExchange`,
  `Papers.arxiv_2303_06320.HasBSExchange.hasDeltaExchange`.
- `Papers.arxiv_2303_06320.dirViolation`,
  `Papers.arxiv_2303_06320.dirViolation_add_lt_of_exists_mul_neg`,
  `Papers.arxiv_2303_06320.dirViolation_add_eq_of_forall_mul_nonneg`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (lines 304–335):
  `Papers.arxiv_2303_06320.HasJumpExchange` (formalizing `feasibleDirStepSet J p q` where the
  printed bullet prints letter `B`), `Papers.arxiv_2303_06320.pairZeroTwo`,
  `Papers.arxiv_2303_06320.isJumpSystem_pairZeroTwo`,
  `Papers.arxiv_2303_06320.not_isHoleFree_pairZeroTwo`.
- `arXiv:2303.06320v1`, Section 3 (lines 345–387):
  `Papers.arxiv_2303_06320.HasDeltaExchange`, `Papers.arxiv_2303_06320.IsDeltaMatroid`,
  `Papers.arxiv_2303_06320.HasBSExchange`,
  `Papers.arxiv_2303_06320.HasBSExchange.hasDeltaExchange`.
- `arXiv:2303.06320v1`, Section 3.2 (`\label{lem:v}`, lines 554–572):
  `Papers.arxiv_2303_06320.dirViolation`,
  `Papers.arxiv_2303_06320.dirViolation_eq_zero_iff_mem_feasibleDirStepSet`,
  `Papers.arxiv_2303_06320.dirViolation_add_lt_of_exists_mul_neg`,
  `Papers.arxiv_2303_06320.dirViolation_add_eq_of_forall_mul_nonneg`.

## Formalization notes

- In `arXiv:2303.06320v1`, Section 2 (`arxiv.tex:270`), the displayed formula for `P(f)` prints
  `p ∈ ℤ^V` instead of `p ∈ ℝ^V`. `not_convex_intBisubmodularPolyhedron_inter_intPoints_unit` and
  `not_exists_pos_ray_intPoints_unitSimplex` show that restricting `P(f)` to `ℤ^V` violates
  convexity and the positive-ray tangent-cone characterization.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

/-! ### Source Line 270 Counterexample Witnesses (`P(f) ⊆ V → ℝ` vs. Integer-Only Variant) -/

section Line270Witness

/-- The integer bisubmodular function on `Unit` cutting out the unit interval `[0, 1]`. -/
def unitIntervalBisubFun : (Unit → SignType) → WithTop ℤ :=
  fun x ↦ match x () with | 0 => 0 | 1 => 1 | -1 => 0

/-- Definitional unfolding lemma for `unitIntervalBisubFun`. -/
theorem unitIntervalBisubFun_def :
    unitIntervalBisubFun = fun x ↦ match x () with | 0 => 0 | 1 => 1 | -1 => 0 := rfl

/-- `unitIntervalBisubFun` is integer bisubmodular. -/
theorem isIntBisubmodular_unitIntervalBisubFun : IsIntBisubmodular unitIntervalBisubFun := by
  refine ⟨rfl, fun x y ↦ ?_⟩
  simp only [unitIntervalBisubFun, vecSqcap_apply, vecSqcup_apply]
  cases x () <;> cases y () <;> decide

/-- `fun _ ↦ 1 / 2` lies in `intBisubmodularPolyhedron unitIntervalBisubFun`. -/
theorem half_mem_intBisubmodularPolyhedron_unitInterval :
    (fun _ : Unit ↦ (1 / 2 : ℝ)) ∈ intBisubmodularPolyhedron unitIntervalBisubFun := by
  intro x; cases hx : x ()
  · simp [castIntBisubFun_apply, unitIntervalBisubFun, hx, dotProduct, signVecReal_apply]
  · simpa [castIntBisubFun_apply, unitIntervalBisubFun, hx] using WithTop.coe_le_coe.mpr
      (by simp [dotProduct, signVecReal_apply, hx] :
        (fun _ : Unit ↦ (1 / 2 : ℝ)) ⬝ᵥ signVecReal x ≤ ((0 : ℤ) : ℝ))
  · simpa [castIntBisubFun_apply, unitIntervalBisubFun, hx] using WithTop.coe_le_coe.mpr
      (by simp [dotProduct, signVecReal_apply, hx]; norm_num :
        (fun _ : Unit ↦ (1 / 2 : ℝ)) ⬝ᵥ signVecReal x ≤ ((1 : ℤ) : ℝ))

/-- `fun _ ↦ 1 / 2` does not lie in `intPoints Unit`. -/
theorem half_notMem_intPoints_unit : (fun _ : Unit ↦ (1 / 2 : ℝ)) ∉ intPoints Unit := by
  intro ⟨z, hz⟩; have h0 := congrFun hz (); simp only [Pi.intCastAddMonoidHom_apply] at h0
  have := Int.cast_injective (by push_cast; linarith : ((2 * z () : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
  omega

/-- Excluding fractional points breaks convexity of `P(unitIntervalBisubFun) ∩ intPoints Unit`. -/
theorem not_convex_intBisubmodularPolyhedron_inter_intPoints_unit :
    ¬ Convex ℝ (intBisubmodularPolyhedron unitIntervalBisubFun ∩ intPoints Unit) := by
  intro hconv
  have h0 : (0 : Unit → ℝ) ∈ intBisubmodularPolyhedron unitIntervalBisubFun ∩ intPoints Unit :=
    ⟨fun x ↦ by cases hx : x () <;> simp [castIntBisubFun_apply, unitIntervalBisubFun, hx],
      zero_mem_intPoints⟩
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) ∈
      intBisubmodularPolyhedron unitIntervalBisubFun ∩ intPoints Unit := by
    refine ⟨fun x ↦ ?_, ⟨fun _ ↦ 1, by ext; simp⟩⟩
    cases hx : x ()
    · simp [castIntBisubFun_apply, unitIntervalBisubFun, hx, dotProduct, signVecReal_apply]
    · simpa [castIntBisubFun_apply, unitIntervalBisubFun, hx] using WithTop.coe_le_coe.mpr
        (by simp [dotProduct, signVecReal_apply, hx] :
          (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ signVecReal x ≤ ((0 : ℤ) : ℝ))
    · simp [castIntBisubFun_apply, unitIntervalBisubFun, hx, dotProduct, signVecReal_apply]
  have hmid := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : Unit → ℝ) + (1 / 2 : ℝ) • (fun _ : Unit ↦ (1 : ℝ)) =
      fun _ ↦ 1 / 2 by ext; simp] at hmid
  exact half_notMem_intPoints_unit hmid.2

/-- No open segment `(0, ε)` along `fun _ ↦ 1` stays in `P(unitIntervalBisubFun) ∩ intPoints Unit`.
-/
theorem forall_pos_exists_mem_Ioo_notMem_int_unit (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) ε,
      (0 : Unit → ℝ) + t • (fun _ ↦ 1) ∉
        intBisubmodularPolyhedron unitIntervalBisubFun ∩ intPoints Unit := by
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, fun ⟨_, ⟨z, hz⟩⟩ ↦ ?_⟩
  have h0 := congrFun hz ()
  simp only [Pi.intCastAddMonoidHom_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
    smul_eq_mul, mul_one, zero_add] at h0
  have hz_pos : 0 < z () := Int.cast_pos.mp (h0 ▸ lt_min (by positivity) (by norm_num))
  have hz_lt : z () < 1 := Int.cast_lt.mp (by
    simpa using h0 ▸ lt_of_le_of_lt (min_le_right (ε / 2) (1 / 2)) (by norm_num))
  omega

/-- On `Fin 2`, `unitSimplexBisubFun x = 1` when `1 ∈ {x 0, x 1}` and `0` otherwise, cutting out
`{(x₀, x₁) ≥ 0 | x₀ + x₁ ≤ 1}`. -/
def unitSimplexBisubFun : (Fin 2 → SignType) → WithTop ℤ :=
  fun x ↦ if x 0 = 1 ∨ x 1 = 1 then (1 : ℤ) else (0 : ℤ)

/-- Definitional unfolding lemma for `unitSimplexBisubFun`. -/
theorem unitSimplexBisubFun_def : unitSimplexBisubFun = fun x : Fin 2 → SignType ↦
    if x 0 = 1 ∨ x 1 = 1 then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ) := rfl
@[simp, grind =] theorem unitSimplexBisubFun_apply (x : Fin 2 → SignType) :
    unitSimplexBisubFun x =
      if x 0 = 1 ∨ x 1 = 1 then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ) := rfl

/-- `unitSimplexBisubFun` is integer bisubmodular. -/
theorem isIntBisubmodular_unitSimplexBisubFun : IsIntBisubmodular unitSimplexBisubFun := by
  refine ⟨by simp, fun x y ↦ ?_⟩
  have h01 : ∀ z : Fin 2 → SignType,
      (0 : WithTop ℤ) ≤ unitSimplexBisubFun z ∧ unitSimplexBisubFun z ≤ (1 : ℤ) := fun z ↦ by
    rw [unitSimplexBisubFun_apply]; split_ifs <;> decide
  have hcap : ∀ a b : SignType, signSqcap a b = 1 → a = 1 ∧ b = 1 :=
    fun a b ↦ by cases a <;> cases b <;> decide
  have hcup : ∀ a b : SignType, signSqcup a b = 1 → a = 1 ∨ b = 1 :=
    fun a b ↦ by cases a <;> cases b <;> decide
  by_cases hc : signSqcap (x 0) (y 0) = 1 ∨ signSqcap (x 1) (y 1) = 1
  · have hxy : (x 0 = 1 ∨ x 1 = 1) ∧ (y 0 = 1 ∨ y 1 = 1) := by
      rcases hc with h | h <;> [have := hcap _ _ h; have := hcap _ _ h] <;> tauto
    rw [show unitSimplexBisubFun x = (1 : ℤ) by simp [hxy.1],
      show unitSimplexBisubFun y = (1 : ℤ) by simp [hxy.2]]
    exact add_le_add (h01 _).2 (h01 _).2
  · rw [show unitSimplexBisubFun (vecSqcap x y) = (0 : ℤ) by simp [hc]]
    by_cases hu : signSqcup (x 0) (y 0) = 1 ∨ signSqcup (x 1) (y 1) = 1
    · have hxy : (x 0 = 1 ∨ x 1 = 1) ∨ (y 0 = 1 ∨ y 1 = 1) := by
        rcases hu with h | h <;> [have := hcup _ _ h; have := hcup _ _ h] <;> tauto
      rcases hxy with hx | hy
      · rw [show unitSimplexBisubFun x = (1 : ℤ) by simp [hx],
          WithTop.coe_zero, zero_add]
        exact (h01 _).2.trans (by simpa using add_le_add (le_rfl : (1 : WithTop ℤ) ≤ 1) (h01 y).1)
      · rw [show unitSimplexBisubFun y = (1 : ℤ) by simp [hy],
          WithTop.coe_zero, zero_add]
        exact (h01 _).2.trans (by simpa using add_le_add (h01 x).1 (le_rfl : (1 : WithTop ℤ) ≤ 1))
    · rw [show unitSimplexBisubFun (vecSqcup x y) = (0 : ℤ) by simp [hu]]
      exact add_le_add (h01 _).1 (h01 _).1

/-- On `Fin 2`, `(1, 1)` is a feasible positive-ray direction at `0` in
`intBisubmodularPolyhedron unitSimplexBisubFun`, yet no `ε > 0` puts `0 + ε • (1, 1)` in
`intBisubmodularPolyhedron unitSimplexBisubFun ∩ intPoints (Fin 2)`. -/
theorem not_exists_pos_ray_intPoints_unitSimplex :
    ((0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • (fun _ ↦ 1) ∈
        intBisubmodularPolyhedron unitSimplexBisubFun) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ (0 : Fin 2 → ℝ) + ε • (fun _ ↦ 1) ∈
        intBisubmodularPolyhedron unitSimplexBisubFun ∩ intPoints (Fin 2) := by
  constructor
  · intro x
    have hle : ((0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • (fun _ ↦ 1)) ⬝ᵥ signVecReal x ≤
        if x 0 = 1 ∨ x 1 = 1 then ((1 : ℤ) : ℝ) else ((0 : ℤ) : ℝ) := by
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [dotProduct, Fin.sum_univ_two, signVecReal_apply, hx0, hx1] <;> norm_num
    by_cases h : x 0 = 1 ∨ x 1 = 1 <;>
    · simp only [h, ↓reduceIte] at hle
      simpa [castIntBisubFun_apply, h] using WithTop.coe_le_coe.mpr hle
  · rintro ⟨ε, hε, hmem, ⟨z, hz⟩⟩
    have hz0 := congrFun hz 0
    simp only [Pi.intCastAddMonoidHom_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, zero_add] at hz0
    have hpos : (0 : ℤ) < z 0 := Int.cast_pos.mp (hz0.symm ▸ hε)
    have h11 : ((0 : Fin 2 → ℝ) + ε • (fun _ : Fin 2 ↦ 1)) ⬝ᵥ signVecReal (fun _ ↦ 1) ≤
        (1 : ℝ) := by
      have hx := hmem (fun _ ↦ 1)
      simp only [castIntBisubFun_apply, unitSimplexBisubFun_apply, or_self, ↓reduceIte,
        WithTop.map_coe, WithTop.coe_le_coe, Int.cast_one] at hx
      exact hx
    simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, zero_add, signVecReal_apply, SignType.coe_one] at h11
    have : z 0 ≤ 0 := by
      by_contra h1; have : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ z 0)
      linarith
    omega

end Line270Witness

/-! ### Exchange Axioms `(J-EXC)`, `(Δ-EXC)`, `(BS-EXC)`, and Directional Violation -/

section ExchangeAndViolation

variable {V : Type*} [Fintype V]

/-- Root-step form of the jump-system exchange axiom `(J-EXC)` on `J ⊆ V → ℤ`. -/
def HasJumpExchange (J : Set (V → ℤ)) : Prop :=
  ∀ p ∈ J, ∀ q ∈ J, ∀ u ∈ Function.support (q - p),
    (∃ α ∈ feasibleDirStepSet J p q, u ∈ Function.support α) ∨
      (2 ≤ (p u - q u).natAbs ∧
        ∃ s ∈ dirStepSet p q, l1NormInt s = 1 ∧ u ∈ Function.support s ∧ p + 2 • s ∈ J)

/-- Definitional unfolding lemma for `HasJumpExchange`. -/
theorem hasJumpExchange_def (J : Set (V → ℤ)) :
    HasJumpExchange J =
      (∀ p ∈ J, ∀ q ∈ J, ∀ u ∈ Function.support (q - p),
        (∃ α ∈ feasibleDirStepSet J p q, u ∈ Function.support α) ∨
          (2 ≤ (p u - q u).natAbs ∧
            ∃ s ∈ dirStepSet p q, l1NormInt s = 1 ∧ u ∈ Function.support s ∧ p + 2 • s ∈ J)) := rfl

theorem hasJumpExchange_iff {J : Set (V → ℤ)} :
    HasJumpExchange J ↔
      ∀ p ∈ J, ∀ q ∈ J, ∀ u ∈ Function.support (q - p),
        (∃ α ∈ feasibleDirStepSet J p q, u ∈ Function.support α) ∨
          (2 ≤ (p u - q u).natAbs ∧
            ∃ s ∈ dirStepSet p q, l1NormInt s = 1 ∧ u ∈ Function.support s ∧ p + 2 • s ∈ J) :=
  Iff.rfl

private lemma stepSet_eq_single_of_support [DecidableEq V] {p q σ : V → ℤ} {u : V}
    (hσ : σ ∈ stepSet p q) (hu : σ u ≠ 0) :
    σ = Pi.single u (if p u < q u then (1 : ℤ) else -1) := by
  rcases mem_stepSet_iff_exists_single.mp hσ with ⟨w, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩
  · have hwu : w = u := by by_contra hne; exact hu (by simp [hne])
    subst hwu; simp [hw]
  · have hwu : w = u := by by_contra hne; exact hu (by simp [hne])
    subst hwu; simp [show ¬ p w < q w by omega]

private lemma jump_of_hasJumpExchange_aux {J : Set (V → ℤ)}
    (hJ : HasJumpExchange J) {p q σ : V → ℤ} (hp : p ∈ J) (hq : q ∈ J)
    (hσ : σ ∈ stepSet p q) {u : V} (hu_supp : u ∈ Function.support (q - p))
    (hσu : σ u ≠ 0) :
    p + σ ∈ J ∨ ∃ τ ∈ stepSet (p + σ) q, p + σ + τ ∈ J := by
  classical
  rcases hJ p hp q hq u hu_supp with ⟨α, ⟨hα_dir, hpα⟩, hα_u⟩ | ⟨h2, s, hs_dir, hs1, hsu, hp2s⟩
  · rcases mem_rootStepSet_iff_single_or_pair.mp hα_dir.1 with
        ⟨w, sw, hsw, rfl⟩ | ⟨v₁, v₂, hv12, s₁, hs1', s₂, hs2', rfl⟩
    · have hwu : w = u := by by_contra hne; exact hα_u (by simp [hne])
      subst hwu
      have hsw' : sw = -1 ∨ sw = 1 := by simpa using hsw
      have hs_step : Pi.single w sw ∈ stepSet p q := mem_dirStepSet_and_l1NormInt_eq_one_iff.mp
        ⟨hα_dir, by rw [l1NormInt_single]; rcases hsw' with rfl | rfl <;> rfl⟩
      exact Or.inl (((stepSet_eq_single_of_support hs_step hα_u).trans
        (stepSet_eq_single_of_support hσ hσu).symm) ▸ hpα)
    · have hne_or : u = v₁ ∨ u = v₂ := by
        by_contra hnone; push Not at hnone
        exact hα_u (by simp [Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
      rcases hne_or with rfl | rfl
      · have hpair := (single_add_single_mem_dirStepSet_iff hv12 hs1' hs2').mp hα_dir
        have hs10 : s₁ = -1 ∨ s₁ = 1 := by simpa using hs1'
        have heq := (stepSet_eq_single_of_support hpair.1 (by
          rcases hs10 with rfl | rfl <;> simp)).trans (stepSet_eq_single_of_support hσ hσu).symm
        exact Or.inr ⟨Pi.single v₂ s₂, heq ▸ hpair.2, by rwa [← heq, add_assoc]⟩
      · have hpair := (single_add_single_mem_dirStepSet_iff hv12.symm hs2' hs1').mp
          (by simpa [add_comm] using hα_dir)
        have hs20 : s₂ = -1 ∨ s₂ = 1 := by simpa using hs2'
        have heq := (stepSet_eq_single_of_support hpair.1 (by
          rcases hs20 with rfl | rfl <;> simp)).trans (stepSet_eq_single_of_support hσ hσu).symm
        refine Or.inr ⟨Pi.single v₁ s₁, heq ▸ hpair.2, ?_⟩
        rw [← heq, add_assoc, add_comm (Pi.single u s₂ : V → ℤ)]; exact hpα
  · have hs_step := mem_dirStepSet_and_l1NormInt_eq_one_iff.mp ⟨hs_dir, hs1⟩
    have heq : s = σ := (stepSet_eq_single_of_support hs_step hsu).trans
      (stepSet_eq_single_of_support hσ hσu).symm
    subst heq; rcases mem_stepSet_iff_exists_single.mp hσ with ⟨w, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ <;>
    · have hwu : w = u := by by_contra hne; exact hσu (by simp [hne])
      subst hwu
      refine Or.inr ⟨Pi.single w _, ?_, by simpa [two_smul, add_assoc] using hp2s⟩
      · first
        | (rw [piSingle_one_mem_stepSet_iff, Pi.add_apply, Pi.single_eq_same]; omega)
        | (rw [piSingle_neg_one_mem_stepSet_iff, Pi.add_apply, Pi.single_eq_same]; omega)

/-- Equivalence between the root-step exchange axiom `(J-EXC)` and `IsJumpSystem`. -/
theorem hasJumpExchange_iff_isJumpSystem {J : Set (V → ℤ)} :
    HasJumpExchange J ↔ IsJumpSystem J := by
  classical
  constructor
  · intro hJ p hp q hq σ hσ
    rcases mem_stepSet_iff_exists_single.mp hσ with ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ <;>
      exact jump_of_hasJumpExchange_aux hJ hp hq hσ (u := u)
        (by simp only [Function.mem_support, Pi.sub_apply]; omega) (by simp)
  · intro hJ p hp q hq u hu
    simp only [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hu
    let c : ℤ := if p u < q u then 1 else -1
    have hc : c ∈ ({-1, 1} : Set ℤ) := by dsimp [c]; split_ifs <;> simp
    let s : V → ℤ := Pi.single u c
    have hs_step : s ∈ stepSet p q := by
      dsimp [s, c]; split_ifs with hlt
      · exact piSingle_one_mem_stepSet_iff.mpr hlt
      · exact piSingle_neg_one_mem_stepSet_iff.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hu)
    have hsu : u ∈ Function.support s := by dsimp [s, c]; split_ifs <;> simp
    have hs_dir := mem_dirStepSet_and_l1NormInt_eq_one_iff.mpr hs_step
    rcases hJ p hp q hq s hs_step with hps | ⟨τ, hτ_step, hpτ⟩
    · exact Or.inl ⟨s, ⟨hs_dir.1, hps⟩, hsu⟩
    · rcases mem_stepSet_iff_exists_single.mp hτ_step with ⟨v, ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩ <;>
        by_cases hvu : v = u
      · subst hvu; dsimp [s, c] at hv hs_step hsu hs_dir hpτ ⊢
        split_ifs at hv hs_step hsu hs_dir hpτ ⊢ with hlt
        · simp only [Pi.single_eq_same] at hv
          exact Or.inr ⟨by omega, Pi.single v 1, hs_dir.1, hs_dir.2, hsu,
            by simpa [two_smul, add_assoc] using hpτ⟩
        · simp only [Pi.single_eq_same] at hv; omega
      · exact Or.inl ⟨s + Pi.single v 1, ⟨(single_add_single_mem_dirStepSet_iff (Ne.symm hvu) hc
            (by simp)).mpr ⟨hs_step, hτ_step⟩, by rwa [← add_assoc]⟩, by
          dsimp [s, c]; rw [Function.mem_support, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hvu), add_zero]; split_ifs <;> norm_num⟩
      · subst hvu; dsimp [s, c] at hv hs_step hsu hs_dir hpτ ⊢
        split_ifs at hv hs_step hsu hs_dir hpτ ⊢ with hlt
        · simp only [Pi.single_eq_same] at hv; omega
        · simp only [Pi.single_eq_same] at hv
          exact Or.inr ⟨by omega, Pi.single v (-1), hs_dir.1, hs_dir.2, hsu,
            by simpa [two_smul, add_assoc] using hpτ⟩
      · exact Or.inl ⟨s + Pi.single v (-1), ⟨(single_add_single_mem_dirStepSet_iff (Ne.symm hvu) hc
            (by simp)).mpr ⟨hs_step, hτ_step⟩, by rwa [← add_assoc]⟩, by
          dsimp [s, c]; rw [Function.mem_support, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hvu), add_zero]; split_ifs <;> norm_num⟩

/-- The two-point jump system `{0, 2}` on `Unit`, witnessing that jump systems need not be
hole-free or BS-convex. -/
def pairZeroTwo : Set (Unit → ℤ) := {0, fun _ ↦ 2}

/-- Definitional unfolding lemma for `pairZeroTwo`. -/
theorem pairZeroTwo_def : pairZeroTwo = ({0, fun _ ↦ 2} : Set (Unit → ℤ)) := rfl

/-- `pairZeroTwo` is nonempty. -/
theorem pairZeroTwo_nonempty : pairZeroTwo.Nonempty := ⟨0, Set.mem_insert _ _⟩

/-- `pairZeroTwo = {0, 2}` is a jump system. -/
theorem isJumpSystem_pairZeroTwo : IsJumpSystem pairZeroTwo := by
  rw [pairZeroTwo_def, isJumpSystem_pair_iff]; simp [l1DistInt_def, l1NormInt_def]

/-- `pairZeroTwo = {0, 2}` satisfies `(J-EXC)`. -/
theorem hasJumpExchange_pairZeroTwo : HasJumpExchange pairZeroTwo :=
  hasJumpExchange_iff_isJumpSystem.mpr isJumpSystem_pairZeroTwo

/-- `pairZeroTwo = {0, 2}` is not hole-free because `1` lies in its convex hull. -/
theorem not_isHoleFree_pairZeroTwo : ¬ IsHoleFree pairZeroTwo := by
  intro hhf; let p : Unit → ℤ := fun _ ↦ 1
  have hmem : Pi.intCastAddMonoidHom Unit p ∈ convexHull ℝ (Pi.intCastAddMonoidHom Unit ''
      pairZeroTwo) := by
    have hmid := (convex_convexHull ℝ (Pi.intCastAddMonoidHom Unit '' pairZeroTwo))
      (subset_convexHull ℝ _ ⟨0, Set.mem_insert _ _, rfl⟩)
      (subset_convexHull ℝ _ ⟨fun _ ↦ 2, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 / 2 : ℝ) • Pi.intCastAddMonoidHom Unit 0 +
        (1 / 2 : ℝ) • Pi.intCastAddMonoidHom Unit (fun _ ↦ 2) =
        Pi.intCastAddMonoidHom Unit p by ext; simp [p]] at hmid
  rcases isHoleFree_iff_forall_mem_convexHull.mp hhf p hmem with hp0 | hp2 <;>
    exact absurd (congrFun ‹_› ()) (by simp [p])

/-- `pairZeroTwo = {0, 2}` is not BS-convex because it is not hole-free. -/
theorem not_isBSConvexSet_pairZeroTwo : ¬ IsBSConvexSet pairZeroTwo :=
  fun h ↦ not_isHoleFree_pairZeroTwo h.isHoleFree

/-- The Δ-exchange axiom `(Δ-EXC)` on `B ⊆ V → ℤ`. -/
def HasDeltaExchange (B : Set (V → ℤ)) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∀ u ∈ Function.support (q - p),
    ∃ α ∈ feasibleDirStepSet B p q, u ∈ Function.support α

/-- Definitional unfolding lemma for `HasDeltaExchange`. -/
theorem hasDeltaExchange_def (B : Set (V → ℤ)) : HasDeltaExchange B = (∀ p ∈ B, ∀ q ∈ B,
    ∀ u ∈ Function.support (q - p), ∃ α ∈ feasibleDirStepSet B p q, u ∈ Function.support α) := rfl

theorem hasDeltaExchange_iff {B : Set (V → ℤ)} : HasDeltaExchange B ↔ (∀ p ∈ B, ∀ q ∈ B,
    ∀ u ∈ Function.support (q - p), ∃ α ∈ feasibleDirStepSet B p q, u ∈ Function.support α) :=
  Iff.rfl

/-- Every set satisfying `(Δ-EXC)` satisfies `(J-EXC)`. -/
theorem HasDeltaExchange.hasJumpExchange {B : Set (V → ℤ)} (hB : HasDeltaExchange B) :
    HasJumpExchange B := fun p hp q hq u hu ↦ Or.inl (hB p hp q hq u hu)

/-- Every set satisfying `(Δ-EXC)` is a jump system. -/
theorem HasDeltaExchange.isJumpSystem {B : Set (V → ℤ)} (hB : HasDeltaExchange B) :
    IsJumpSystem B := hasJumpExchange_iff_isJumpSystem.mp hB.hasJumpExchange

/-- Intersecting a `(Δ-EXC)` set with an integer box preserves `(Δ-EXC)`. -/
theorem HasDeltaExchange.inter_box {B : Set (V → ℤ)} (hB : HasDeltaExchange B) (l u : V → ℤ) :
    HasDeltaExchange (B ∩ {x | ∀ v, l v ≤ x v ∧ x v ≤ u v}) := by
  rintro p ⟨hpB, hpbox⟩ q ⟨hqB, hqbox⟩ w hw
  rcases hB p hpB q hqB w hw with ⟨α, ⟨hα_dir, hpα⟩, hαw⟩
  refine ⟨α, ⟨hα_dir, hpα, fun v ↦ ?_⟩, hαw⟩
  have hbet := coord_between_of_mem_dirStepSet hα_dir v
  exact ⟨le_trans (le_min (hpbox v).1 (hqbox v).1) hbet.1,
    le_trans hbet.2 (max_le (hpbox v).2 (hqbox v).2)⟩

/-- A nonempty `{0, 1}`-valued set `B ⊆ V → ℤ` satisfying `(Δ-EXC)` is a *Δ-matroid*. -/
def IsDeltaMatroid (B : Set (V → ℤ)) : Prop :=
  B.Nonempty ∧ (∀ p ∈ B, ∀ v, p v = 0 ∨ p v = 1) ∧ HasDeltaExchange B

/-- Definitional unfolding lemma for `IsDeltaMatroid`. -/
theorem isDeltaMatroid_def (B : Set (V → ℤ)) : IsDeltaMatroid B =
    (B.Nonempty ∧ (∀ p ∈ B, ∀ v, p v = 0 ∨ p v = 1) ∧ HasDeltaExchange B) := rfl

/-- On nonempty `{0, 1}`-valued sets, `IsDeltaMatroid B ↔ IsJumpSystem B`. -/
theorem isDeltaMatroid_iff_isJumpSystem {B : Set (V → ℤ)} (hB : B.Nonempty)
    (h01 : ∀ p ∈ B, ∀ v, p v = 0 ∨ p v = 1) : IsDeltaMatroid B ↔ IsJumpSystem B := by
  refine ⟨fun h ↦ h.2.2.isJumpSystem, fun hJ ↦ ⟨hB, h01, fun p hp q hq u hu ↦ ?_⟩⟩
  rcases hasJumpExchange_iff_isJumpSystem.mpr hJ p hp q hq u hu with h1 | ⟨h2, _⟩
  · exact h1
  · have := h01 p hp u; have := h01 q hq u; omega

/-- The bisubmodular exchange axiom `(BS-EXC)` on `B ⊆ V → ℤ`. -/
def HasBSExchange (B : Set (V → ℤ)) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∃ (k : ℕ) (α : Fin k → (V → ℤ)),
    (∀ i, α i ∈ feasibleDirStepSet B p q) ∧
      Pi.intCastAddMonoidHom V p + ∑ i : Fin k, (1 / 2 : ℝ) • Pi.intCastAddMonoidHom V (α i) =
        Pi.intCastAddMonoidHom V q

/-- Definitional unfolding lemma for `HasBSExchange`. -/
theorem hasBSExchange_def (B : Set (V → ℤ)) : HasBSExchange B =
    (∀ p ∈ B, ∀ q ∈ B, ∃ (k : ℕ) (α : Fin k → (V → ℤ)), (∀ i, α i ∈ feasibleDirStepSet B p q) ∧
      Pi.intCastAddMonoidHom V p + ∑ i : Fin k, (1 / 2 : ℝ) • Pi.intCastAddMonoidHom V (α i) =
        Pi.intCastAddMonoidHom V q) := rfl

theorem hasBSExchange_iff {B : Set (V → ℤ)} : HasBSExchange B ↔
    ∀ p ∈ B, ∀ q ∈ B, ∃ (k : ℕ) (α : Fin k → (V → ℤ)), (∀ i, α i ∈ feasibleDirStepSet B p q) ∧
      Pi.intCastAddMonoidHom V p + ∑ i : Fin k, (1 / 2 : ℝ) • Pi.intCastAddMonoidHom V (α i) =
        Pi.intCastAddMonoidHom V q := Iff.rfl

/-- Integer-arithmetic form of `(BS-EXC)`: `2 • p + ∑ i, α i = 2 • q`. -/
theorem hasBSExchange_iff_two_smul_eq {B : Set (V → ℤ)} : HasBSExchange B ↔
    ∀ p ∈ B, ∀ q ∈ B, ∃ (k : ℕ) (α : Fin k → (V → ℤ)),
      (∀ i, α i ∈ feasibleDirStepSet B p q) ∧ 2 • p + ∑ i : Fin k, α i = 2 • q := by
  refine forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦ exists_congr fun k ↦
    exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  have hinj : Function.Injective (Pi.intCastAddMonoidHom V) :=
    fun _ _ h ↦ funext fun u ↦ Int.cast_injective (congrFun h u)
  refine ⟨fun h ↦ hinj (funext fun u ↦ ?_), fun h ↦ funext fun u ↦ ?_⟩
  · have hu := congrFun h u
    simp only [Pi.add_apply, Pi.intCastAddMonoidHom_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, two_smul, Int.cast_add, Int.cast_sum] at hu ⊢; linarith
  · have hr : ((2 • p + ∑ i : Fin k, α i) u : ℝ) = ((2 • q) u : ℝ) :=
      by exact_mod_cast congrFun h u
    simp only [Pi.add_apply, Pi.intCastAddMonoidHom_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, two_smul, Int.cast_add, Int.cast_sum] at hr ⊢; linarith

/-- `(BS-EXC)` implies `(Δ-EXC)`. -/
theorem HasBSExchange.hasDeltaExchange {B : Set (V → ℤ)} (hB : HasBSExchange B) :
    HasDeltaExchange B := by
  intro p hp q hq u hu
  rcases hasBSExchange_iff_two_smul_eq.mp hB p hp q hq with ⟨k, α, hα, heq⟩
  by_contra hnone; push Not at hnone
  have h0 : ∀ i : Fin k, α i u = 0 := fun i ↦ by_contra fun hne ↦ hnone (α i) (hα i) hne
  have hu_eq := congrFun heq u
  simp only [Pi.add_apply, two_smul, Finset.sum_apply, h0, Finset.sum_const_zero, add_zero] at hu_eq
  simp only [Function.mem_support, Pi.sub_apply] at hu; omega

/-- The directional violation `v(r) = ∑_{u : r u * (q u - p u) ≤ 0} |r u|` of `r : V → ℤ`. -/
def dirViolation (p q r : V → ℤ) : ℕ :=
  by classical exact ∑ u ∈ Finset.univ.filter (fun u ↦ r u * (q u - p u) ≤ 0), (r u).natAbs

/-- Definitional unfolding lemma for `dirViolation`. -/
theorem dirViolation_def (p q r : V → ℤ) : dirViolation p q r =
    (by classical exact ∑ u ∈ Finset.univ.filter (fun u ↦ r u * (q u - p u) ≤ 0),
      (r u).natAbs) := rfl

/-- Expression for `dirViolation p q r` as a sum over all `u : V`. -/
theorem dirViolation_eq_sum_univ (p q r : V → ℤ) : dirViolation p q r =
    ∑ u : V, (by classical exact if r u * (q u - p u) ≤ 0 then (r u).natAbs else 0) := by
  classical
  simp [dirViolation, Finset.sum_filter]

/-- For `α ∈ rootStepSet V`, `dirViolation p q α = 0` iff `α ∈ dirStepSet p q`. -/
theorem dirViolation_eq_zero_iff_mem_dirStepSet {p q α : V → ℤ} (hα : α ∈ rootStepSet V) :
    dirViolation p q α = 0 ↔ α ∈ dirStepSet p q := by
  classical
  rw [dirViolation_eq_sum_univ, Finset.sum_eq_zero_iff, mem_dirStepSet_iff_forall_support]
  simp only [Finset.mem_univ, forall_true_left, ite_eq_right_iff, Int.natAbs_eq_zero]
  exact ⟨fun h ↦ ⟨hα, fun u hu ↦ by_contra fun hle ↦ hu (h u (not_lt.mp hle))⟩,
    fun ⟨_, h⟩ u hle ↦ by_contra fun hu ↦ not_lt_of_ge hle (h u hu)⟩

/-- For `α ∈ feasibleStepSet B p`, `dirViolation p q α = 0` iff `α ∈ feasibleDirStepSet B p q`. -/
theorem dirViolation_eq_zero_iff_mem_feasibleDirStepSet {B : Set (V → ℤ)} {p q α : V → ℤ}
    (hα : α ∈ feasibleStepSet B p) :
    dirViolation p q α = 0 ↔ α ∈ feasibleDirStepSet B p q := by
  rw [dirViolation_eq_zero_iff_mem_dirStepSet hα.1]; exact ⟨fun h ↦ ⟨h, hα.2⟩, fun h ↦ h.1⟩

private lemma mneg {d : ℤ} (hd : d < 0) (x : ℤ) : x * d ≤ 0 ↔ 0 ≤ x :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
private lemma mpos {d : ℤ} (hd : 0 < d) (x : ℤ) : x * d ≤ 0 ↔ x ≤ 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma coordViolation_add_le (d a b : ℤ) :
    (if (a + b) * d ≤ 0 then (a + b).natAbs else 0) ≤
      (if a * d ≤ 0 then a.natAbs else 0) + (if b * d ≤ 0 then b.natAbs else 0) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp only [mneg hd]; split_ifs <;> omega
  · simp only [mul_zero, le_refl, ↓reduceIte]; exact Int.natAbs_add_le a b
  · simp only [mpos hd]; split_ifs <;> omega

private lemma coordViolation_add_lt_of_mul_neg {d a b : ℤ} (hab : a * b < 0) :
    (if (a + b) * d ≤ 0 then (a + b).natAbs else 0) <
      (if a * d ≤ 0 then a.natAbs else 0) + (if b * d ≤ 0 then b.natAbs else 0) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp only [mneg hd]; rcases mul_neg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  · simp only [mul_zero, le_refl, ↓reduceIte]
    rcases mul_neg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [mpos hd]; rcases mul_neg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

private lemma coordViolation_add_eq_of_mul_nonneg {d a b : ℤ} (hab : 0 ≤ a * b) :
    (if (a + b) * d ≤ 0 then (a + b).natAbs else 0) =
      (if a * d ≤ 0 then a.natAbs else 0) + (if b * d ≤ 0 then b.natAbs else 0) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp only [mneg hd]
    rcases mul_nonneg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  · simp only [mul_zero, le_refl, ↓reduceIte]
    rcases mul_nonneg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [mpos hd]
    rcases mul_nonneg_iff.mp hab with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

/-- Strict subadditivity of `dirViolation` whenever `r` and `r'` have opposite nonzero signs at
some coordinate. -/
theorem dirViolation_add_lt_of_exists_mul_neg {p q r r' : V → ℤ} (h : ∃ u : V, r u * r' u < 0) :
    dirViolation p q (r + r') < dirViolation p q r + dirViolation p q r' := by
  classical
  rcases h with ⟨u, hu⟩; simp only [dirViolation_eq_sum_univ, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun v _ ↦ coordViolation_add_le (q v - p v) (r v) (r' v))
    ⟨u, Finset.mem_univ u, coordViolation_add_lt_of_mul_neg hu⟩

/-- Additivity of `dirViolation` whenever `r u * r' u ≥ 0` on all coordinates. -/
theorem dirViolation_add_eq_of_forall_mul_nonneg {p q r r' : V → ℤ} (h : ∀ u : V, 0 ≤ r u * r' u) :
    dirViolation p q (r + r') = dirViolation p q r + dirViolation p q r' := by
  classical
  simp only [dirViolation_eq_sum_univ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ coordViolation_add_eq_of_mul_nonneg (h u)

end ExchangeAndViolation

end Papers.arxiv_2303_06320
