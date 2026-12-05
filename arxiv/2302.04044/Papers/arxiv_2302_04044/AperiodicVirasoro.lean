module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04044.AperiodicWitt

/-!
# The Aperiodic Virasoro Algebra $\mathfrak{V}(\mathcal{F}_{\alpha, 0}(\Omega))$

Formalization of Section 4.1 of Daniele Corradetti, David Chester, Raymond Aschheim, and Klee
Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 542–624, Tables 6–7).
All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Virasoro 2-cocycle**: `aperVirasoroForm`, `aperVirasoroForm_def`, `aperVirasoroForm_gen`,
  `aperVirasoroForm_skew`, `aperVirasoroForm_self`, `aperVirasoroForm_cocycle`,
  `aperVirasoroTwoCochain`, `aperVirasoroTwoCocycle`.
- **Central extension & bracket**: `AperiodicVirasoro`, `aperVirasoroExtension`,
  `aperVirasoro_proj_isCentralExtension`, `AperiodicVirasoro.gen`, `AperiodicVirasoro.centralC`,
  `AperiodicVirasoro.centralC_mem_center`, `AperiodicVirasoro.centralC_ne_zero`,
  `AperiodicVirasoro.bracket_gen_gen`, `nontrivial_aperiodicVirasoro`,
  `aperiodicVirasoro_nonvacuity`.
- **Cohomological non-triviality, Tables 6–7 & central-term signs**:
  `aperVirasoroTwoCocycle_notMem_twoCoboundary`, `aperVirasoro_zero_zero_table6`,
  `aperVirasoro_one_zero_table7`, `AperiodicVirasoro.bracket_gen_neg_four_four_ne_pos`,
  `AperiodicVirasoro.bracket_gen_neg_three_three_ne_pos`,
  `AperiodicVirasoro.bracket_gen_neg_two_two_ne_pos`.
-/

namespace Papers.arxiv_2302_04044

open scoped Papers.arxiv_2302_04044

public section

open PaperLib

/-! ## Section 4.1: Aperiodic Virasoro Extension -/

section VirasoroExtension

/-- The Virasoro `R`-bilinear form on `AperiodicWitt R α 0`, sending `(L_n, L_m)` to
`((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R)` when `n + m = 0` and `0` otherwise. -/
noncomputable def aperVirasoroForm (R : Type*) [CommRing R] [Invertible (12 : R)] (α : ℝ) :
    AperiodicWitt R α 0 →ₗ[R] AperiodicWitt R α 0 →ₗ[R] R :=
  (Finsupp.linearCombination R fun n : ℤ ↦
      Finsupp.linearCombination R fun m : ℤ ↦
        if n + m = 0 then ((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0).compl₁₂
    (AperiodicWitt.ofFinsuppLinearEquiv R α 0).symm.toLinearMap
    (AperiodicWitt.ofFinsuppLinearEquiv R α 0).symm.toLinearMap

/-- Definitional unfolding of `aperVirasoroForm`. -/
theorem aperVirasoroForm_def (R : Type*) [CommRing R] [Invertible (12 : R)] (α : ℝ) :
    aperVirasoroForm R α =
      (Finsupp.linearCombination R fun n : ℤ ↦
          Finsupp.linearCombination R fun m : ℤ ↦
            if n + m = 0 then ((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0).compl₁₂
        (AperiodicWitt.ofFinsuppLinearEquiv R α 0).symm.toLinearMap
        (AperiodicWitt.ofFinsuppLinearEquiv R α 0).symm.toLinearMap := by rfl

/-- Evaluation of `aperVirasoroForm` on basis generators `(L_n, L_m)`. -/
@[simp, grind =] theorem aperVirasoroForm_gen (R : Type*) [CommRing R] [Invertible (12 : R)]
    (α : ℝ) (n m : ℤ) :
    aperVirasoroForm R α (AperiodicWitt.gen R α 0 n) (AperiodicWitt.gen R α 0 m) =
      if n + m = 0 then ((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0 := by
  simp [aperVirasoroForm_def]

/-- Skew-symmetry of `aperVirasoroForm R α`. -/
theorem aperVirasoroForm_skew (R : Type*) [CommRing R] [Invertible (12 : R)] (α : ℝ)
    (u v : AperiodicWitt R α 0) : aperVirasoroForm R α u v = -aperVirasoroForm R α v u := by
  have heq : aperVirasoroForm R α + (aperVirasoroForm R α).flip = 0 := by
    refine (AperiodicWitt.basis R α 0).ext fun n ↦ (AperiodicWitt.basis R α 0).ext fun m ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      AperiodicWitt.basis_apply, aperVirasoroForm_gen]
    by_cases hnm : n + m = 0
    · obtain rfl : m = -n := by omega
      simp only [show n + -n = 0 by omega, show -n + n = 0 by omega, ↓reduceIte, ← add_mul]
      rw [← Int.cast_add, show n * (n ^ 2 - 1) + -n * ((-n) ^ 2 - 1) = 0 by ring, Int.cast_zero,
        zero_mul]
    · simp only [hnm, show ¬m + n = 0 by omega, ↓reduceIte, add_zero]
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (DFunLike.congr_fun heq u) v)

/-- Alternating property of `aperVirasoroForm R α`. -/
@[simp, grind =] theorem aperVirasoroForm_self (R : Type*) [CommRing R] [Invertible (12 : R)]
    (α : ℝ) (u : AperiodicWitt R α 0) : aperVirasoroForm R α u u = 0 := by
  have h2 : (2 : R) * aperVirasoroForm R α u u = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (aperVirasoroForm_skew R α u u)
  have h := congrArg (fun x ↦ ((6 : R) * ⅟(12 : R)) * x) h2
  rw [← mul_assoc, mul_zero] at h
  have h12 : ((6 : R) * ⅟(12 : R)) * (2 : R) = 1 := by
    calc ((6 : R) * ⅟(12 : R)) * (2 : R) = (12 : R) * ⅟(12 : R) := by ring
      _ = 1 := mul_invOf_self _
  simpa [h12] using h

private lemma virasoro_cutoff_cocycle_of_fst_eq_zero {α : ℝ} (hα : α = 0 ∨ α = 1) {y z : ℤ}
    (hyz : 0 + y + z = 0) :
    wittCutoff α 0 0 y * (0 - y) * z * (z ^ 2 - 1) +
      wittCutoff α 0 y z * (y - z) * 0 * (0 ^ 2 - 1) +
      wittCutoff α 0 z 0 * (z - 0) * y * (y ^ 2 - 1) = 0 := by
  obtain rfl : z = -y := by omega
  have h0 : wittCutoff α 0 0 y = wittCutoff α 0 (-y) 0 := by rcases hα with rfl | rfl <;> simp
  rw [h0]; ring

private lemma fibExplicit_star_mem_Ioo_of_ne_zero {α : ℝ} (hα : α = 0 ∨ α = 1) {k : ℤ}
    (hk : k ≠ 0) : dirichletToReal (dirichletStar (fibExplicit α 0 k)) ∈ Set.Ioo (-1 + α) α := by
  have hIoc := GoldenRatioExpansion.fibExplicit_star_mem_Ioc α 0 k
  simp only [Int.cast_zero, add_zero, Set.mem_Ioc] at hIoc
  refine ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ?_⟩
  intro heq
  rw [GoldenRatioExpansion.dirichletToReal_dirichletStar_eq_sub_div,
    GoldenRatioExpansion.fibExplicit_re, GoldenRatioExpansion.fibExplicit_im] at heq
  simp only [add_zero] at heq
  rcases hα with rfl | rfl
  · simp only [add_zero] at heq
    exact GoldenRatioExpansion.int_div_goldenRatio_ne_int hk
      ⌊(k : ℝ) / Real.goldenRatio⌋ (by linarith)
  · exact GoldenRatioExpansion.int_div_goldenRatio_ne_int hk
      (⌊(k : ℝ) / Real.goldenRatio + 1⌋ - 1) (by push_cast; linarith)

private lemma wittCutoff_eq_const_of_Ioo_sum {α : ℝ} (hα : α = 0 ∨ α = 1) {x y z : ℤ}
    (hxyz : x + y + z = 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    wittCutoff α 0 x y = wittCutoff α 0 y z ∧ wittCutoff α 0 y z = wittCutoff α 0 z x := by
  have hfx := fibExplicit_star_mem_Ioo_of_ne_zero hα hx
  have hfy := fibExplicit_star_mem_Ioo_of_ne_zero hα hy
  have hfz := fibExplicit_star_mem_Ioo_of_ne_zero hα hz
  set S : ℤ := ⌊(x : ℝ) / Real.goldenRatio + α⌋ +
    ⌊(y : ℝ) / Real.goldenRatio + α⌋ + ⌊(z : ℝ) / Real.goldenRatio + α⌋
  have hsum : dirichletToReal (dirichletStar (fibExplicit α 0 x)) +
      dirichletToReal (dirichletStar (fibExplicit α 0 y)) +
      dirichletToReal (dirichletStar (fibExplicit α 0 z)) = (S : ℝ) := by
    simp only [GoldenRatioExpansion.dirichletToReal_dirichletStar_eq_sub_div,
      GoldenRatioExpansion.fibExplicit_re, GoldenRatioExpansion.fibExplicit_im, add_zero, S,
      Int.cast_add]
    have hxz : (x : ℝ) + (y : ℝ) + (z : ℝ) = 0 := by exact_mod_cast hxyz
    calc _ = (⌊(x : ℝ) / Real.goldenRatio + α⌋ : ℝ) + ⌊(y : ℝ) / Real.goldenRatio + α⌋ +
          ⌊(z : ℝ) / Real.goldenRatio + α⌋ - ((x : ℝ) + y + z) / Real.goldenRatio := by ring
      _ = _ := by rw [hxz, zero_div, sub_zero]
  have cut_one (a b c : ℤ)
      (hc : dirichletToReal (dirichletStar (fibExplicit α 0 c)) ∈ Set.Ioo (-1 + α) α)
      (heq : dirichletToReal (dirichletStar (fibExplicit α 0 a)) +
        dirichletToReal (dirichletStar (fibExplicit α 0 b)) =
        (-1 + 2 * α) - dirichletToReal (dirichletStar (fibExplicit α 0 c))) :
      wittCutoff α 0 a b = 1 := by
    rw [Set.mem_Ioo] at hc
    rw [wittCutoff_eq_one_iff, heq]; simp only [Int.cast_zero, add_zero, Set.mem_Ioc]
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have cut_zero (a b c : ℤ)
      (hc : dirichletToReal (dirichletStar (fibExplicit α 0 c)) ∈ Set.Ioo (-1 + α) α)
      (heq : dirichletToReal (dirichletStar (fibExplicit α 0 a)) +
        dirichletToReal (dirichletStar (fibExplicit α 0 b)) =
        (-2 + 4 * α) - dirichletToReal (dirichletStar (fibExplicit α 0 c)))
      (hbad : (α = 0 → (-2 + 4 * α) - dirichletToReal (dirichletStar (fibExplicit α 0 c)) ≤ -1) ∧
        (α = 1 → 1 < (-2 + 4 * α) - dirichletToReal (dirichletStar (fibExplicit α 0 c)))) :
      wittCutoff α 0 a b = 0 := by
    rw [Set.mem_Ioo] at hc
    rw [wittCutoff_eq_zero_iff, heq]; simp only [Int.cast_zero, add_zero, Set.mem_Ioc, not_and]
    rcases hα with rfl | rfl
    · intro hlo; exfalso; linarith [hbad.1 rfl]
    · intro _; linarith [hbad.2 rfl]
  rcases hα with rfl | rfl
  · have hfx' := hfx; have hfy' := hfy; have hfz' := hfz
    simp only [add_zero, Set.mem_Ioo] at hfx' hfy' hfz'
    have hS : S = -1 ∨ S = -2 := by
      have : -3 < S ∧ S < 0 := ⟨by exact_mod_cast (by linarith : (-3 : ℝ) < S),
        by exact_mod_cast (by linarith : (S : ℝ) < 0)⟩
      omega
    rcases hS with hS | hS
    · rw [hS, Int.cast_neg, Int.cast_one] at hsum
      have c1 := cut_one x y z hfz (by linarith)
      have c2 := cut_one y z x hfx (by linarith)
      have c3 := cut_one z x y hfy (by linarith)
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
    · rw [hS] at hsum; push_cast at hsum
      have c1 := cut_zero x y z hfz (by linarith) ⟨fun _ ↦ by linarith, fun h ↦ by norm_num at h⟩
      have c2 := cut_zero y z x hfx (by linarith) ⟨fun _ ↦ by linarith, fun h ↦ by norm_num at h⟩
      have c3 := cut_zero z x y hfy (by linarith) ⟨fun _ ↦ by linarith, fun h ↦ by norm_num at h⟩
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
  · have hfx' := hfx; have hfy' := hfy; have hfz' := hfz
    simp only [neg_add_cancel, Set.mem_Ioo] at hfx' hfy' hfz'
    have hS : S = 1 ∨ S = 2 := by
      have : 0 < S ∧ S < 3 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < S),
        by exact_mod_cast (by linarith : (S : ℝ) < 3)⟩
      omega
    rcases hS with hS | hS
    · rw [hS, Int.cast_one] at hsum
      have c1 := cut_one x y z hfz (by linarith)
      have c2 := cut_one y z x hfx (by linarith)
      have c3 := cut_one z x y hfy (by linarith)
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
    · rw [hS] at hsum; push_cast at hsum
      have c1 := cut_zero x y z hfz (by linarith) ⟨fun h ↦ by norm_num at h, fun _ ↦ by linarith⟩
      have c2 := cut_zero y z x hfx (by linarith) ⟨fun h ↦ by norm_num at h, fun _ ↦ by linarith⟩
      have c3 := cut_zero z x y hfy (by linarith) ⟨fun h ↦ by norm_num at h, fun _ ↦ by linarith⟩
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩

private lemma virasoro_cutoff_cocycle_int {α : ℝ} (hα : α = 0 ∨ α = 1) {x y z : ℤ}
    (hxyz : x + y + z = 0) :
    wittCutoff α 0 x y * (x - y) * z * (z ^ 2 - 1) +
      wittCutoff α 0 y z * (y - z) * x * (x ^ 2 - 1) +
      wittCutoff α 0 z x * (z - x) * y * (y ^ 2 - 1) = 0 := by
  by_cases hx : x = 0
  · subst hx; exact virasoro_cutoff_cocycle_of_fst_eq_zero hα hxyz
  by_cases hy : y = 0
  · subst hy; linarith [virasoro_cutoff_cocycle_of_fst_eq_zero hα (by omega : 0 + z + x = 0)]
  by_cases hz : z = 0
  · subst hz; linarith [virasoro_cutoff_cocycle_of_fst_eq_zero hα (by omega : 0 + x + y = 0)]
  obtain ⟨h12, h23⟩ := wittCutoff_eq_const_of_Ioo_sum hα hxyz hx hy hz
  rw [← h23, ← h12]
  obtain rfl : z = -x - y := by omega
  ring

/-- **2-cocycle identity** for `aperVirasoroForm R α` when `α = 0 ∨ α = 1`:
`ω([u, v], w) + ω([v, w], u) + ω([w, u], v) = 0`. -/
theorem aperVirasoroForm_cocycle (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) (u v w : AperiodicWitt R α 0) :
    aperVirasoroForm R α ⁅u, v⁆ w + aperVirasoroForm R α ⁅v, w⁆ u +
      aperVirasoroForm R α ⁅w, u⁆ v = 0 := by
  let C : AperiodicWitt R α 0 →ₗ[R] AperiodicWitt R α 0 →ₗ[R]
      AperiodicWitt R α 0 →ₗ[R] R :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ aperVirasoroForm R α ⁅x, y⁆ z + aperVirasoroForm R α ⁅y, z⁆ x +
                aperVirasoroForm R α ⁅z, x⁆ y
              map_add' := fun _ _ ↦ by simp; ring
              map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
          map_add' := fun _ _ ↦ by ext1; simp; ring
          map_smul' := fun _ _ ↦ by ext1; simp [smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ by ext1; ext1; simp; ring
      map_smul' := fun _ _ ↦ by ext1; ext1; simp [smul_eq_mul]; ring }
  have hC : C = 0 := (AperiodicWitt.basis R α 0).ext fun x ↦
    (AperiodicWitt.basis R α 0).ext fun y ↦ (AperiodicWitt.basis R α 0).ext fun z ↦ by
      change aperVirasoroForm R α ⁅AperiodicWitt.gen R α 0 x, AperiodicWitt.gen R α 0 y⁆
          (AperiodicWitt.gen R α 0 z) +
        aperVirasoroForm R α ⁅AperiodicWitt.gen R α 0 y, AperiodicWitt.gen R α 0 z⁆
          (AperiodicWitt.gen R α 0 x) +
        aperVirasoroForm R α ⁅AperiodicWitt.gen R α 0 z, AperiodicWitt.gen R α 0 x⁆
          (AperiodicWitt.gen R α 0 y) = 0
      simp only [AperiodicWitt.bracket_gen, ← Int.cast_smul_eq_zsmul R, LinearMap.map_smul,
        LinearMap.smul_apply, smul_eq_mul, aperVirasoroForm_gen]
      by_cases hxyz : x + y + z = 0
      · rw [show x + y = -z by omega, show y + z = -x by omega, show z + x = -y by omega]
        simp only [neg_add_cancel, ↓reduceIte]
        have hpoly : (((wittCutoff α 0 x y * (x - y) : ℤ) : R) * ((-z * ((-z) ^ 2 - 1) : ℤ) : R) +
            ((wittCutoff α 0 y z * (y - z) : ℤ) : R) * ((-x * ((-x) ^ 2 - 1) : ℤ) : R) +
            ((wittCutoff α 0 z x * (z - x) : ℤ) : R) * ((-y * ((-y) ^ 2 - 1) : ℤ) : R)) = 0 := by
          rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← Int.cast_add,
            show wittCutoff α 0 x y * (x - y) * (-z * ((-z) ^ 2 - 1)) +
              wittCutoff α 0 y z * (y - z) * (-x * ((-x) ^ 2 - 1)) +
              wittCutoff α 0 z x * (z - x) * (-y * ((-y) ^ 2 - 1)) = 0 by
                linarith [virasoro_cutoff_cocycle_int hα hxyz], Int.cast_zero]
        calc _ = (((wittCutoff α 0 x y * (x - y) : ℤ) : R) * ((-z * ((-z) ^ 2 - 1) : ℤ) : R) +
              ((wittCutoff α 0 y z * (y - z) : ℤ) : R) * ((-x * ((-x) ^ 2 - 1) : ℤ) : R) +
              ((wittCutoff α 0 z x * (z - x) : ℤ) : R) * ((-y * ((-y) ^ 2 - 1) : ℤ) : R)) *
              ⅟(12 : R) := by
                simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_pow, Int.cast_one]
                ring
          _ = 0 := by rw [hpoly, zero_mul]
      · simp only [hxyz, show ¬y + z + x = 0 by omega, show ¬z + x + y = 0 by omega, ↓reduceIte]
        ring
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hC u) v) w

/-- The Virasoro bilinear form bundled as an alternating `2`-cochain on `AperiodicWitt R α 0`
with values in `TrivialLieModule R (AperiodicWitt R α 0) R`. -/
noncomputable def aperVirasoroTwoCochain (R : Type*) [CommRing R] [Invertible (12 : R)]
    (α : ℝ) [IsAperiodicWittWindow α 0] :
    LieModule.Cohomology.twoCochain R (AperiodicWitt R α 0)
      (TrivialLieModule R (AperiodicWitt R α 0) R) where
  val := (aperVirasoroForm R α).compr₂
    (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).symm.toLinearMap
  property := LieModule.Cohomology.mem_twoCochain_iff.mpr fun u ↦ by
    rw [LinearMap.compr₂_apply, aperVirasoroForm_self, map_zero]

/-- Definitional unfolding of `aperVirasoroTwoCochain`. -/
theorem aperVirasoroTwoCochain_def (R : Type*) [CommRing R] [Invertible (12 : R)]
    (α : ℝ) [IsAperiodicWittWindow α 0] : (aperVirasoroTwoCochain R α).val =
      (aperVirasoroForm R α).compr₂
        (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).symm.toLinearMap := by rfl

/-- Evaluation of `aperVirasoroTwoCochain R α` at `(u, v)`. -/
@[simp, grind =] theorem aperVirasoroTwoCochain_apply (R : Type*) [CommRing R] [Invertible (12 : R)]
    (α : ℝ) [IsAperiodicWittWindow α 0] (u v : AperiodicWitt R α 0) :
    aperVirasoroTwoCochain R α u v =
      (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).symm (aperVirasoroForm R α u v) := by
  rfl

/-- The Virasoro `2`-cocycle in
`twoCocycle R (AperiodicWitt R α 0) (TrivialLieModule R (AperiodicWitt R α 0) R)`. -/
noncomputable def aperVirasoroTwoCocycle (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    LieModule.Cohomology.twoCocycle R (AperiodicWitt R α 0)
      (TrivialLieModule R (AperiodicWitt R α 0) R) where
  val := aperVirasoroTwoCochain R α
  property := by
    rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]; intro u v w
    apply (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).injective
    simp only [aperVirasoroTwoCochain_apply, map_add, LinearEquiv.apply_symm_apply]
    have hjac := aperVirasoroForm_cocycle R hα u v w
    have h1 := aperVirasoroForm_skew R α u ⁅v, w⁆
    have h2 : aperVirasoroForm R α v ⁅u, w⁆ = aperVirasoroForm R α ⁅w, u⁆ v := by
      rw [aperVirasoroForm_skew R α v ⁅u, w⁆, ← lie_skew w u, map_neg, LinearMap.neg_apply]
    linear_combination -hjac + h1 - h2

/-- Underlying `2`-cochain of `aperVirasoroTwoCocycle R hα`. -/
@[simp, grind =] theorem coe_aperVirasoroTwoCocycle (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    (aperVirasoroTwoCocycle R hα).val = aperVirasoroTwoCochain R α := by rfl

/-- Evaluation of `aperVirasoroTwoCocycle R hα` at `(u, v)`. -/
@[grind =] theorem aperVirasoroTwoCocycle_apply (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (u v : AperiodicWitt R α 0) :
    (aperVirasoroTwoCocycle R hα).val u v =
      (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).symm (aperVirasoroForm R α u v) := by
  rfl

/-- The **aperiodic Virasoro Lie algebra** $\mathfrak{V}(\mathcal{F}_{\alpha, 0}(\Omega))$
for `α = 0 ∨ α = 1`, defined as the central extension sheared by `aperVirasoroTwoCocycle R hα`. -/
abbrev AperiodicVirasoro (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :=
  LieAlgebra.ofTwoCocycle (aperVirasoroTwoCocycle R hα)

/-- The bundled central Lie algebra extension
`0 → TrivialLieModule R (AperiodicWitt R α 0) R → AperiodicVirasoro R hα → AperiodicWitt R α 0 → 0`.
-/
noncomputable def aperVirasoroExtension (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    LieAlgebra.Extension R (TrivialLieModule R (AperiodicWitt R α 0) R) (AperiodicWitt R α 0) :=
  LieAlgebra.Extension.ofTwoCocycle (aperVirasoroTwoCocycle R hα)

/-- Definitional unfolding of `aperVirasoroExtension`. -/
theorem aperVirasoroExtension_def (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] : aperVirasoroExtension R hα =
      LieAlgebra.Extension.ofTwoCocycle (aperVirasoroTwoCocycle R hα) := by rfl

/-- The canonical projection `AperiodicVirasoro R hα →ₗ⁅R⁆ AperiodicWitt R α 0` is surjective
with kernel contained in `LieAlgebra.center R (AperiodicVirasoro R hα)`. -/
theorem aperVirasoro_proj_isCentralExtension (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    Function.Surjective (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle R hα)) ∧
      (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle R hα)).ker ≤
        LieAlgebra.center R (AperiodicVirasoro R hα) := by
  refine ⟨LieAlgebra.ofTwoCocycle.proj_surjective (aperVirasoroTwoCocycle R hα), fun x hx ↦ ?_⟩
  have hx1 : ((LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)).symm x).1 = 0 :=
    (LieAlgebra.ofTwoCocycle.mem_ker_proj (aperVirasoroTwoCocycle R hα)).mp hx
  have hx_eq : x =
      TrivialLieModule.equiv R (AperiodicWitt R α 0) R
          ((LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)).symm x).2 •
        LieAlgebra.ofTwoCocycle.centralElement (aperVirasoroTwoCocycle R hα) := by
    have hp : (LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)).symm x =
        (0, ((LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)).symm x).2) :=
      Prod.ext hx1 rfl
    have hq := congrArg (LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)) hp
    rw [Equiv.apply_symm_apply, LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement,
      show ((0 : AperiodicWitt R α 0), (0 : TrivialLieModule R (AperiodicWitt R α 0) R)) = 0
        from rfl,
      LieAlgebra.of_zero, zero_add] at hq
    exact hq
  rw [hx_eq]
  exact SMulMemClass.smul_mem _
    (LieAlgebra.ofTwoCocycle.centralElement_mem_center (aperVirasoroTwoCocycle R hα))

namespace AperiodicVirasoro

/-- The `n`-th Witt generator $L_n$ lifted into `AperiodicVirasoro R hα`. -/
noncomputable def gen (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (n : ℤ) :
    AperiodicVirasoro R hα :=
  LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα) (AperiodicWitt.gen R α 0 n, 0)

/-- Definitional unfolding of `AperiodicVirasoro.gen`. -/
theorem gen_def (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (n : ℤ) :
    gen R hα n =
      LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα) (AperiodicWitt.gen R α 0 n, 0) := by rfl

/-- The central generator $C = (0, 1)$ of `AperiodicVirasoro R hα`. -/
noncomputable def centralC (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] : AperiodicVirasoro R hα :=
  LieAlgebra.ofTwoCocycle.centralElement (aperVirasoroTwoCocycle R hα)

/-- Definitional unfolding of `AperiodicVirasoro.centralC`. -/
theorem centralC_def (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    centralC R hα = LieAlgebra.ofTwoCocycle.centralElement (aperVirasoroTwoCocycle R hα) := by rfl

/-- `centralC R hα` lies in `LieAlgebra.center R (AperiodicVirasoro R hα)`. -/
theorem centralC_mem_center (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    centralC R hα ∈ LieAlgebra.center R (AperiodicVirasoro R hα) :=
  LieAlgebra.ofTwoCocycle.centralElement_mem_center (aperVirasoroTwoCocycle R hα)

/-- `centralC R hα` is nonzero over every nontrivial commutative ring `R`. -/
theorem centralC_ne_zero (R : Type*) [CommRing R] [Invertible (12 : R)] [Nontrivial R]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] : centralC R hα ≠ 0 :=
  LieAlgebra.ofTwoCocycle.centralElement_ne_zero (aperVirasoroTwoCocycle R hα)

/-- Every generator `gen R hα n` commutes with `centralC R hα`. -/
@[simp, grind =] theorem bracket_gen_centralC (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (n : ℤ) :
    ⁅gen R hα n, centralC R hα⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R _ _ _).mp (centralC_mem_center R hα) (gen R hα n)

/-- `centralC R hα` commutes with every generator `gen R hα n`. -/
@[simp, grind =] theorem bracket_centralC_gen (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (n : ℤ) :
    ⁅centralC R hα, gen R hα n⁆ = 0 := by rw [← lie_skew, bracket_gen_centralC, neg_zero]

/-- Commutation relation in `AperiodicVirasoro R hα` on `(gen R hα n, gen R hα m)`. -/
@[simp, grind =] theorem bracket_gen_gen (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] (n m : ℤ) :
    ⁅gen R hα n, gen R hα m⁆ =
      (wittCutoff α 0 n m * (n - m) : ℤ) • gen R hα (n + m) +
        (if n + m = 0 then ((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0) • centralC R hα := by
  rw [gen_def, gen_def, LieAlgebra.bracket_ofTwoCocycle]
  simp only [Equiv.symm_apply_apply, lie_zero, sub_zero, add_zero,
    LieModule.Cohomology.twoCochain_val_apply, aperVirasoroTwoCocycle_apply, aperVirasoroForm_gen]
  change LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)
      (⁅AperiodicWitt.gen R α 0 n, AperiodicWitt.gen R α 0 m⁆,
        (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).symm
          (if n + m = 0 then ((n * (n ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0)) = _
  rw [AperiodicWitt.bracket_gen, LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement,
    LinearEquiv.apply_symm_apply]
  congr 1
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, gen_def,
    ← LieAlgebra.of_smul, Prod.smul_mk, smul_zero]

end AperiodicVirasoro

/-- `AperiodicVirasoro R hα` is nontrivial over every nontrivial commutative ring `R`
in which `12` is invertible. -/
theorem nontrivial_aperiodicVirasoro (R : Type*) [CommRing R] [Invertible (12 : R)]
    [Nontrivial R] {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    Nontrivial (AperiodicVirasoro R hα) :=
  ⟨⟨AperiodicVirasoro.centralC R hα, 0, AperiodicVirasoro.centralC_ne_zero R hα⟩⟩

/-- Over every nontrivial commutative ring `R` with `Invertible (12 : R)`, the Virasoro
`2`-cocycle `aperVirasoroTwoCocycle R hα` is not a `2`-coboundary for `α = 0` or `α = 1`. -/
theorem aperVirasoroTwoCocycle_notMem_twoCoboundary (R : Type*) [CommRing R] [Invertible (12 : R)]
    [Nontrivial R] {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    (aperVirasoroTwoCocycle R hα :
        LieModule.Cohomology.twoCochain R (AperiodicWitt R α 0)
          (TrivialLieModule R (AperiodicWitt R α 0) R)) ∉
      LinearMap.range (LieModule.Cohomology.d₁₂ R (AperiodicWitt R α 0)
        (TrivialLieModule R (AperiodicWitt R α 0) R)) := by
  rintro ⟨f, hf⟩
  let lam : AperiodicWitt R α 0 →ₗ[R] R :=
    (TrivialLieModule.equiv R (AperiodicWitt R α 0) R).toLinearMap.comp f
  have hlam : ∀ u v : AperiodicWitt R α 0, aperVirasoroForm R α u v = -lam ⁅u, v⁆ := fun u v ↦ by
    have huv := congrArg (fun c : LieModule.Cohomology.twoCochain R (AperiodicWitt R α 0)
        (TrivialLieModule R (AperiodicWitt R α 0) R) ↦
      TrivialLieModule.equiv R (AperiodicWitt R α 0) R (c u v)) hf
    rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg] at huv
    exact huv.symm
  have h22 := hlam (AperiodicWitt.gen R α 0 2) (AperiodicWitt.gen R α 0 (-2))
  rw [aperVirasoroForm_gen, show (2 : ℤ) + -2 = 0 by norm_num] at h22
  simp only [↓reduceIte, show ((2 * (2 ^ 2 - 1) : ℤ) : R) = (6 : R) by norm_num,
    AperiodicWitt.bracket_gen] at h22
  have h12_ne : (6 : R) * ⅟(12 : R) ≠ 0 := fun hx ↦ one_ne_zero
    (calc (1 : R) = (12 : R) * ⅟(12 : R) := (mul_invOf_self _).symm
      _ = 2 * ((6 : R) * ⅟(12 : R)) := by ring
      _ = 0 := by rw [hx, mul_zero])
  rcases hα with rfl | rfl
  · rw [wittCutoff_zero_zero_two_neg_two, zero_mul, zero_zsmul, map_zero, neg_zero] at h22
    exact h12_ne h22
  · have h11 := hlam (AperiodicWitt.gen R 1 0 1) (AperiodicWitt.gen R 1 0 (-1))
    rw [aperVirasoroForm_gen, show (1 : ℤ) + -1 = 0 by norm_num] at h11
    simp only [↓reduceIte, show ((1 * (1 ^ 2 - 1) : ℤ) : R) = 0 by norm_num, zero_mul,
      AperiodicWitt.bracket_gen] at h11
    rw [wittCutoff_one_zero_one_neg_one, one_mul, show (1 : ℤ) - -1 = 2 by norm_num,
      show (1 : ℤ) + -1 = 0 by norm_num, map_zsmul] at h11
    rw [wittCutoff_one_zero_two_neg_two, one_mul, show (2 : ℤ) - -2 = 4 by norm_num,
      show (2 : ℤ) + -2 = 0 by norm_num, map_zsmul,
      show (4 : ℤ) • lam (AperiodicWitt.gen R 1 0 0) =
        (2 : ℤ) • ((2 : ℤ) • lam (AperiodicWitt.gen R 1 0 0)) by rw [smul_smul]; norm_num,
      neg_eq_zero.mp h11.symm, smul_zero, neg_zero] at h22
    exact h12_ne h22

private lemma zipWith_map_map {α β γ δ : Type*} (f : α → β) (g : α → γ) (h : β → γ → δ) :
    ∀ l : List α, l.map (fun a ↦ h (f a) (g a)) = List.zipWith h (l.map f) (l.map g)
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (zipWith_map_map f g h l)

private lemma table6_central_coeffs (R : Type*) [CommRing R] [Invertible (12 : R)] :
    (([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map fun n ↦
        if m + n = 0 then ((m * (m ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0) =
      [ [0, 0, 0, 0, (-5 : R), 0, 0, 0], [0, 0, 0, (-2 : R), 0, 0, 0, 0],
        [0, 0, -((6 : R) * ⅟(12 : R)), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0] ] := by
  have h5 : (4 : R) * (4 ^ 2 - 1) * ⅟(12 : R) = 5 := by
    rw [show (4 : R) * (4 ^ 2 - 1) = 5 * 12 by ring, mul_assoc, mul_invOf_self, mul_one]
  have h2 : (3 : R) * (3 ^ 2 - 1) * ⅟(12 : R) = 2 := by
    rw [show (3 : R) * (3 ^ 2 - 1) = 2 * 12 by ring, mul_assoc, mul_invOf_self, mul_one]
  have h6 : (2 : R) * (2 ^ 2 - 1) * ⅟(12 : R) = 6 * ⅟(12 : R) := by ring
  simp [h5, h2, h6]

private lemma map_aperVirasoro_bracket_eq_zipWith (R : Type*) [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦
        ⁅AperiodicVirasoro.gen R hα m, AperiodicVirasoro.gen R hα n⁆)) =
      List.zipWith (List.zipWith fun p c ↦
          p.1 • AperiodicVirasoro.gen R hα p.2 + c • AperiodicVirasoro.centralC R hα)
        (([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map fun m ↦
          ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map fun n ↦
            (wittCutoff α 0 m n * (m - n), m + n))
        (([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map fun m ↦
          ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map fun n ↦
            if m + n = 0 then ((m * (m ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) else 0) := by
  rw [← zipWith_map_map]; refine List.map_congr_left fun m _ ↦ ?_
  rw [← zipWith_map_map]; refine List.map_congr_left fun n _ ↦ ?_
  exact AperiodicVirasoro.bracket_gen_gen R hα m n

/-- Verification of sample commutation relations for $\mathfrak{V}(\mathcal{F}_{0, 0}(\Omega))$
on rows $L_{-4}, \dots, L_4$ and columns $L_0, \dots, L_7$. -/
theorem aperVirasoro_zero_zero_table6 (R : Type*) [CommRing R] [Invertible (12 : R)] :
    let h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 := Or.inl rfl
    let L := AperiodicVirasoro.gen R h0
    let C := AperiodicVirasoro.centralC R h0
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ ⁅L m, L n⁆)) =
      [ [(-4 : ℤ) • L (-4), 0, (-6 : ℤ) • L (-2), 0,
          (-5 : R) • C, (-9 : ℤ) • L 1, 0, (-11 : ℤ) • L 3],
        [(-3 : ℤ) • L (-3), (-4 : ℤ) • L (-2), (-5 : ℤ) • L (-1), (-2 : R) • C,
          (-7 : ℤ) • L 1, (-8 : ℤ) • L 2, (-9 : ℤ) • L 3, (-10 : ℤ) • L 4],
        [(-2 : ℤ) • L (-2), 0, (-((6 : R) * ⅟(12 : R))) • C, 0, 0, (-7 : ℤ) • L 3, 0, 0],
        [-L (-1), 0, (-3 : ℤ) • L 1, 0, (-5 : ℤ) • L 3, (-6 : ℤ) • L 4, 0, (-8 : ℤ) • L 6],
        [0, -L 1, (-2 : ℤ) • L 2, (-3 : ℤ) • L 3,
          (-4 : ℤ) • L 4, (-5 : ℤ) • L 5, (-6 : ℤ) • L 6, (-7 : ℤ) • L 7],
        [L 1, 0, -L 3, 0, 0, (-4 : ℤ) • L 6, 0, (-6 : ℤ) • L 8],
        [(2 : ℤ) • L 2, L 3, 0, 0, (-2 : ℤ) • L 6, (-3 : ℤ) • L 7, (-4 : ℤ) • L 8, (-5 : ℤ) • L 9],
        [(3 : ℤ) • L 3, 0, 0, 0, 0, (-2 : ℤ) • L 8, 0, 0],
        [(4 : ℤ) • L 4, 0, (2 : ℤ) • L 6, 0, 0, -L 9, 0, (-3 : ℤ) • L 11] ] := by
  intro h0 L C
  rw [map_aperVirasoro_bracket_eq_zipWith R h0, wittCutoff_zero_zero_table4_coeffs,
    table6_central_coeffs R]
  simp only [L, C, List.zipWith, one_zsmul, neg_one_zsmul, zero_smul, add_zero, zero_add]

/-- Verification of sample commutation relations for $\mathfrak{V}(\mathcal{F}_{1, 0}(\Omega))$
on rows $L_{-4}, \dots, L_4$ and columns $L_0, \dots, L_7$. -/
theorem aperVirasoro_one_zero_table7 (R : Type*) [CommRing R] [Invertible (12 : R)] :
    let h1 : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1 := Or.inr rfl
    let L := AperiodicVirasoro.gen R h1
    let C := AperiodicVirasoro.centralC R h1
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ ⁅L m, L n⁆)) =
      [ [0, (-5 : ℤ) • L (-3), 0, (-7 : ℤ) • L (-1),
          (-8 : ℤ) • L 0 + (-5 : R) • C, 0, (-10 : ℤ) • L 2, 0],
        [0, 0, 0, (-6 : ℤ) • L 0 + (-2 : R) • C, 0, 0, 0, 0],
        [0, (-3 : ℤ) • L (-1), (-4 : ℤ) • L 0 + (-((6 : R) * ⅟(12 : R))) • C, (-5 : ℤ) • L 1,
          (-6 : ℤ) • L 2, 0, (-8 : ℤ) • L 4, (-9 : ℤ) • L 5],
        [0, (-2 : ℤ) • L 0, 0, (-4 : ℤ) • L 2, 0, 0, (-7 : ℤ) • L 5, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, (-2 : ℤ) • L 4, (-3 : ℤ) • L 5, 0, (-5 : ℤ) • L 7, 0],
        [0, 0, 0, -L 5, 0, 0, 0, 0],
        [0, (2 : ℤ) • L 4, L 5, 0, -L 7, 0, (-3 : ℤ) • L 9, (-4 : ℤ) • L 10],
        [0, (3 : ℤ) • L 5, 0, L 7, 0, 0, (-2 : ℤ) • L 10, 0] ] := by
  intro h1 L C
  rw [map_aperVirasoro_bracket_eq_zipWith R h1, wittCutoff_one_zero_table5_coeffs,
    table6_central_coeffs R]
  simp only [L, C, List.zipWith, one_zsmul, neg_one_zsmul, zero_smul, add_zero]

namespace AperiodicVirasoro

private lemma central_smul_inj {R : Type*} [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] {a b : R}
    (h : a • centralC R hα = b • centralC R hα) : a = b := by
  have hc := congrArg (fun v : AperiodicVirasoro R hα ↦
    TrivialLieModule.equiv R (AperiodicWitt R α 0) R
      ((LieAlgebra.ofProd (aperVirasoroTwoCocycle R hα)).symm v).2) h
  simpa [centralC_def, LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement] using hc

private lemma neg_antidiag_ne_pos {R : Type*} [CommRing R] [Invertible (12 : R)]
    {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] {m : ℤ} {c c' : R}
    (hm : ((m * (m ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) = c) (hdiff : c ≠ c') :
    ⁅gen R hα m, gen R hα (-m)⁆ ≠
      (wittCutoff α 0 m (-m) * (2 * m) : ℤ) • gen R hα 0 + c' • centralC R hα := by
  rw [bracket_gen_gen, add_neg_cancel]
  simp only [↓reduceIte, show m - -m = 2 * m by ring, hm]
  exact fun h ↦ hdiff (central_smul_inj hα (add_left_cancel h))

/-- Disproof of a `+5 C` central-term sign at `(L_{-4}, L_4)` in `AperiodicVirasoro R hα`. -/
theorem bracket_gen_neg_four_four_ne_pos (R : Type*) [CommRing R] [Invertible (12 : R)]
    [NeZero (5 : R)] {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    ⁅gen R hα (-4), gen R hα 4⁆ ≠
      (wittCutoff α 0 (-4) 4 * (-8 : ℤ) : ℤ) • gen R hα 0 + (5 : R) • centralC R hα := by
  have hm : (((-4 : ℤ) * ((-4 : ℤ) ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) = -5 := by
    rw [show (((-4 : ℤ) * ((-4 : ℤ) ^ 2 - 1) : ℤ) : R) = (-5 : R) * 12 by norm_num, mul_assoc,
      mul_invOf_self, mul_one]
  refine neg_antidiag_ne_pos hα hm fun h5 ↦ NeZero.ne (5 : R) ?_
  have h25 : (2 : R) * 5 = 0 := by linear_combination -h5
  rw [← one_mul (5 : R), ← mul_invOf_self (12 : R),
    show (12 : R) * ⅟(12 : R) * 5 = ((6 : R) * ⅟(12 : R)) * (2 * 5) by ring, h25, mul_zero]

/-- Disproof of a `+2 C` central-term sign at `(L_{-3}, L_3)` in `AperiodicVirasoro R hα`. -/
theorem bracket_gen_neg_three_three_ne_pos (R : Type*) [CommRing R] [Invertible (12 : R)]
    [Nontrivial R] {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    ⁅gen R hα (-3), gen R hα 3⁆ ≠
      (wittCutoff α 0 (-3) 3 * (-6 : ℤ) : ℤ) • gen R hα 0 + (2 : R) • centralC R hα := by
  have hm : (((-3 : ℤ) * ((-3 : ℤ) ^ 2 - 1) : ℤ) : R) * ⅟(12 : R) = -2 := by
    rw [show (((-3 : ℤ) * ((-3 : ℤ) ^ 2 - 1) : ℤ) : R) = (-2 : R) * 12 by norm_num, mul_assoc,
      mul_invOf_self, mul_one]
  refine neg_antidiag_ne_pos hα hm fun h2 ↦ (one_ne_zero : (1 : R) ≠ 0) ?_
  have h4 : (4 : R) = 0 := by linear_combination -h2
  rw [← mul_invOf_self (12 : R), show (12 : R) * ⅟(12 : R) = 3 * ⅟(12 : R) * 4 by ring, h4,
    mul_zero]

/-- Disproof of a `+(1/2) C` central-term sign at `(L_{-2}, L_2)` in `AperiodicVirasoro R hα`. -/
theorem bracket_gen_neg_two_two_ne_pos (R : Type*) [CommRing R] [Invertible (12 : R)]
    [Nontrivial R] {α : ℝ} (hα : α = 0 ∨ α = 1) [IsAperiodicWittWindow α 0] :
    ⁅gen R hα (-2), gen R hα 2⁆ ≠
      (wittCutoff α 0 (-2) 2 * (-4 : ℤ) : ℤ) • gen R hα 0 +
        ((6 : R) * ⅟(12 : R)) • centralC R hα := by
  refine neg_antidiag_ne_pos (c := -((6 : R) * ⅟(12 : R))) hα (by push_cast; ring)
    fun h6 ↦ (one_ne_zero : (1 : R) ≠ 0) ?_
  rw [← mul_invOf_self (12 : R), show (12 : R) * ⅟(12 : R) =
    (6 : R) * ⅟(12 : R) - -((6 : R) * ⅟(12 : R)) by ring]; linear_combination -h6

end AperiodicVirasoro

section Nonvacuity

/-- Local `Invertible (12 : ℝ)` instance for the Section 4.1 non-vacuity witness. -/
noncomputable local instance instInvertibleTwelveReal : Invertible (12 : ℝ) :=
  invertibleOfNonzero (by norm_num)

/-- Joint non-vacuity witness for `AperiodicVirasoro ℝ` at `α = 0` and `α = 1`, showing both
extensions are nontrivial, surjective onto `AperiodicWitt`, and have central kernel. -/
theorem aperiodicVirasoro_nonvacuity :
    Nontrivial (AperiodicVirasoro ℝ (Or.inl rfl)) ∧
      Nontrivial (AperiodicVirasoro ℝ (Or.inr rfl)) ∧
      (Function.Surjective
          (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle ℝ (Or.inl rfl))) ∧
        (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle ℝ (Or.inl rfl))).ker ≤
          LieAlgebra.center ℝ (AperiodicVirasoro ℝ (Or.inl rfl))) ∧
      (Function.Surjective
          (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle ℝ (Or.inr rfl))) ∧
        (LieAlgebra.ofTwoCocycle.proj (aperVirasoroTwoCocycle ℝ (Or.inr rfl))).ker ≤
          LieAlgebra.center ℝ (AperiodicVirasoro ℝ (Or.inr rfl))) :=
  ⟨nontrivial_aperiodicVirasoro ℝ (Or.inl rfl), nontrivial_aperiodicVirasoro ℝ (Or.inr rfl),
    aperVirasoro_proj_isCentralExtension ℝ (Or.inl rfl),
    aperVirasoro_proj_isCentralExtension ℝ (Or.inr rfl)⟩

end Nonvacuity

end VirasoroExtension

end

end Papers.arxiv_2302_04044
