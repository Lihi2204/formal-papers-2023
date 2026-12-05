module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Ajebbar, Elhoucien Elqorachi, "A
   generalization of the Cosine-Sine functional equation on a semigroup", arXiv:2312.05285 (v1),
   https://arxiv.org/abs/2312.05285. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2312_05285.Defs
public import Papers.arxiv_2312_05285.CosineSine
public import Papers.arxiv_2312_05285.PreliminaryLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Classification of Generalized Cosine–Sine Solutions with Dependent Even Parts
Formalizes Section 4, Theorems 4.1 (`\label{thm1}`, lines 304–330) and 4.2 (`\label{thm2}`,
lines 331–465) of Omar Ajebbar and Elhoucien Elqorachi, *A generalization of the Cosine-Sine
functional equation on a semigroup*, `arXiv:2312.05285v1`, under standard Lean axioms.
## Main declarations
- `Papers.arxiv_2312_05285.IsThm41Form`, `Papers.arxiv_2312_05285.thm_4_1`: bidirectional
  classification when `evenPart σ h` is proportional to `evenPart σ f` and `evenPart σ f` vanishes
  on $S^2$.
- `Papers.arxiv_2312_05285.IsThm42Form`, `Papers.arxiv_2312_05285.thm_4_2`: six-family
  bidirectional classification `(A)–(F)` when `evenPart σ h` is proportional to `evenPart σ f` and
  `evenPart σ f` does not vanish identically on $S^2$.
- `Papers.arxiv_2312_05285.thm_4_1_witness`, `Papers.arxiv_2312_05285.thm_4_2_witness`:
  non-degenerate intended-domain witnesses on semigroups with non-identity involutive
  automorphisms.
## Formalization Notes
- In `arXiv:2312.05285v1`, Theorem 4.2 (`\label{thm2}`, line 332), the coefficient of `m + m^*`
  in `h` of family `(A)` is printed as `\frac{\lambda}{\lambda^2 - 2\mu}` instead of
  `\frac{\lambda}{2(\lambda^2 - 2\mu)}` (compare `(\ref{eq48})`, line 449); line 333 restricts
  `m \neq 0` to `(i)` (though `m = 0` makes `f = k` vanish on $S^2$ in `(ii)` as well); and
  Subcase B2.2.2 (line 463) routes to `(B)` via `\chi_1 = m`, `\chi_2 = 0`,
  `c = (\lambda^2 - 2\mu)/2`. Formalized with these repairs in `IsThm42Form`.
-/
public section
namespace Papers.arxiv_2312_05285
open Function
section Theorem41
/-- The two solution families `(A)` and `(B)` of Theorem 4.1 for the generalized
cosine–sine functional equation when `evenPart σ h` is proportional to `evenPart σ f` and
`evenPart σ f` vanishes on $S^2$. -/
@[expose] def IsThm41Form {S : Type*} [Mul S] (f g h : S → ℂ) : Prop :=
  (f = 0 ∧ h = 0) ∨ (f ≠ 0 ∧ EqOnMulSquare f ∧ ∃ lam : ℂ, g = (-(lam ^ 2 / 2)) • f ∧ h = lam • f)
/-- Definitional equality for `IsThm41Form`. -/
theorem isThm41Form_def {S : Type*} [Mul S] (f g h : S → ℂ) :
    IsThm41Form f g h = ((f = 0 ∧ h = 0) ∨
      (f ≠ 0 ∧ EqOnMulSquare f ∧ ∃ lam : ℂ, g = (-(lam ^ 2 / 2)) • f ∧ h = lam • f)) := rfl
/-- Characterization of `IsThm41Form`. -/
@[simp, grind =]
theorem isThm41Form_iff {S : Type*} [Mul S] (f g h : S → ℂ) :
    IsThm41Form f g h ↔ (f = 0 ∧ h = 0) ∨
      (f ≠ 0 ∧ EqOnMulSquare f ∧ ∃ lam : ℂ, g = (-(lam ^ 2 / 2)) • f ∧ h = lam • f) := Iff.rfl
private theorem thm_4_1_of_evenPart_ne_zero {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hf_ne : f ≠ 0) (hfe_ne : evenPart σ f ≠ 0) (hfe_sq : EqOnMulSquare (evenPart σ f))
    {lam : ℂ} (hhe : evenPart σ h = lam • evenPart σ f) : IsThm41Form f g h := by
  obtain ⟨hge_eq, heq15, heq16⟩ := lem_3_6 hσ heq hfe_ne hfe_sq hhe
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hfe_ne
  have hof_of_fo0 : oddPart σ h = 0 → oddPart σ f = 0 →
      EqOnMulSquare f ∧ ∃ c : ℂ, g = (-(c ^ 2 / 2)) • f ∧ h = c • f := fun hho0 hfo0 ↦ by
    have hf_eq : evenPart σ f = f := by
      have hd := evenPart_add_oddPart_fun σ f; rwa [hfo0, add_zero] at hd
    have hgo_zero : oddPart σ g = 0 := (eq_zero_of_mul_add_mul_symm_eq_zero
      (f := oddPart σ g) (g := evenPart σ f) fun x y ↦ by
        have h1 := heq15 x y; rw [hfo0, hho0] at h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add,
          add_zero] at h1; exact h1.symm).resolve_right hfe_ne
    refine ⟨fun x y ↦ ?_, lam, ?_, ?_⟩
    · rw [← evenPart_add_oddPart σ f (x * y), hfe_sq x y, hfo0, Pi.zero_apply, zero_add]
    · rw [← evenPart_add_oddPart_fun σ g, hge_eq, hgo_zero, add_zero, hf_eq]
    · rw [← evenPart_add_oddPart_fun σ h, hhe, hho0, add_zero, hf_eq]
  refine Or.inr ⟨hf_ne, ?_⟩; by_cases hho0 : oddPart σ h = 0
  · rcases eq_zero_of_mul_add_mul_symm_eq_zero (f := oddPart σ f) (g := oddPart σ g)
      (fun x y ↦ by
        have h1 := heq16 x y; rw [hho0] at h1
        simp only [Pi.zero_apply, mul_zero, add_zero] at h1; exact h1) with hfo0 | hgo0
    · exact hof_of_fo0 hho0 hfo0
    · have hfo_sq : ∀ x y : S, lam ^ 2 * oddPart σ f (x * y) = 0 := fun x y ↦ by
        have h1 := heq15 (x * y) (σ z₀)
        rw [hσ z₀, lem_3_3_oddPart_triple_eq_zero hσ heq x y z₀, hfe_sq x y,
          isInvolutionEven_evenPart hσ f z₀, hgo0, hho0] at h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp (show (-(1 / 2 : ℂ)) *
          (lam ^ 2 * oddPart σ f (x * y)) * evenPart σ f z₀ = 0 by
            linear_combination -h1)).resolve_right hz₀)).resolve_left (by norm_num)
      have hlam_fo : ∀ x : S, lam ^ 4 * oddPart σ f x = 0 := fun x ↦ congrFun
        ((eq_zero_of_mul_add_mul_symm_eq_zero (f := fun y ↦ lam ^ 4 * oddPart σ f y)
          (g := evenPart σ f) fun x y ↦ by
            have h1 := heq15 x y; have hsq := hfo_sq x (σ y); rw [hgo0, hho0] at h1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
            linear_combination 2 * lam ^ 2 * h1 - 2 * hsq).resolve_right hfe_ne) x
      by_cases hlam0 : lam = 0
      · refine ⟨fun x y ↦ ?_, 0, ?_, ?_⟩
        · have h1 := heq15 x (σ y); rw [hσ y, hlam0, hgo0, hho0] at h1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
          rw [← evenPart_add_oddPart σ f (x * y), hfe_sq x y,
            show oddPart σ f (x * y) = 0 by linear_combination h1, add_zero]
        · rw [← evenPart_add_oddPart_fun σ g, hge_eq, hgo0, hlam0]; ext x; simp
        · rw [← evenPart_add_oddPart_fun σ h, hhe, hho0, hlam0]; ext x; simp
      · exact hof_of_fo0 hho0 (funext fun x ↦
          (mul_eq_zero.mp (hlam_fo x)).resolve_left (pow_ne_zero 4 hlam0))
  · have hfo_ne : oddPart σ f ≠ 0 := fun hfo0 ↦ hho0 (funext fun x ↦ by
      have h1 := heq16 x x; rw [hfo0] at h1
      simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add] at h1; exact mul_self_eq_zero.mp h1)
    obtain ⟨x₀, hfox₀⟩ := Function.ne_iff.mp hfo_ne
    have hgx₀ : 2 * oddPart σ f x₀ * oddPart σ g x₀ = -(oddPart σ h x₀ ^ 2) := by
      linear_combination heq16 x₀ x₀
    have hhox₀ : oddPart σ h x₀ ≠ 0 := fun hhox₀ ↦ by
      have hgx₀' : oddPart σ g x₀ = 0 := (mul_eq_zero.mp (show (2 * oddPart σ f x₀) *
        oddPart σ g x₀ = 0 by rw [hhox₀] at hgx₀; linear_combination hgx₀)).resolve_left
        (mul_ne_zero two_ne_zero hfox₀)
      apply hho0; ext z; have h0z := heq16 x₀ z; rw [hhox₀, hgx₀'] at h0z
      simp only [zero_mul, add_zero] at h0z
      have hzz := heq16 z z; rw [(mul_eq_zero.mp h0z).resolve_left hfox₀] at hzz
      simp only [zero_mul, mul_zero, zero_add] at hzz; exact mul_self_eq_zero.mp hzz
    let δ : ℂ := oddPart σ h x₀ / oddPart σ f x₀
    have hho_eq : oddPart σ h = δ • oddPart σ f := funext fun y ↦ by
      have hprop : oddPart σ f x₀ * oddPart σ h y = oddPart σ f y * oddPart σ h x₀ := by
        by_cases hfy : oddPart σ f y = 0
        · have hyy := heq16 y y; rw [hfy] at hyy; simp only [zero_mul, mul_zero, zero_add] at hyy
          rw [hfy, mul_self_eq_zero.mp hyy, mul_zero, zero_mul]
        · have hgy : 2 * oddPart σ f y * oddPart σ g y = -(oddPart σ h y ^ 2) := by
            linear_combination heq16 y y
          exact sub_eq_zero.mp (mul_self_eq_zero.mp (show
            (oddPart σ f x₀ * oddPart σ h y - oddPart σ f y * oddPart σ h x₀) *
            (oddPart σ f x₀ * oddPart σ h y - oddPart σ f y * oddPart σ h x₀) = 0 by
              linear_combination -(2 * oddPart σ f x₀ * oddPart σ f y) * heq16 x₀ y +
                (oddPart σ f x₀ ^ 2) * hgy + (oddPart σ f y ^ 2) * hgx₀))
      apply mul_left_cancel₀ hfox₀; dsimp only [δ, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_div_cancel₀ _ hfox₀]; linear_combination hprop
    have hgo_eq : oddPart σ g = (-(δ ^ 2 / 2)) • oddPart σ f := funext fun y ↦ by
      have h0y := heq16 x₀ y; rw [hho_eq] at h0y hgx₀; simp only [Pi.smul_apply, smul_eq_mul]
        at h0y hgx₀ ⊢; exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 * oddPart σ f x₀ ^ 2) *
        (oddPart σ g y - -(δ ^ 2 / 2) * oddPart σ f y) = 0 by
          linear_combination 2 * oddPart σ f x₀ * h0y - oddPart σ f y * hgx₀)).resolve_left
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hfox₀)))
    have heq_odd_sum : ∀ x y : S, oddPart σ f (x * y) + oddPart σ f (x * σ y) =
        -((δ - lam) ^ 2) * oddPart σ f x * evenPart σ f y := fun x y ↦ by
      have h2 := lem_3_3_oddPart_eq hσ heq x y; rw [hge_eq, hhe, hgo_eq, hho_eq] at h2
      simp only [Pi.smul_apply, smul_eq_mul] at h2; linear_combination h2
    have hdl_sq : ∀ x y : S, (δ - lam) ^ 2 * oddPart σ f (x * y) = 0 := fun x y ↦ by
      have h1 := heq_odd_sum (x * y) z₀; rw [lem_3_3_oddPart_triple_eq_zero hσ heq x y z₀,
        lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z₀), add_zero] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp (show -(((δ - lam) ^ 2 * oddPart σ f (x * y)) *
        evenPart σ f z₀) = 0 by linear_combination -h1))).resolve_right hz₀
    have hdl0 : δ = lam := by
      have h1 := heq_odd_sum x₀ z₀; have hsq1 := hdl_sq x₀ z₀; have hsq2 := hdl_sq x₀ (σ z₀)
      generalize hδ_v : δ = d at h1 hsq1 hsq2 ⊢
      have hm3 : (d - lam) ^ 2 = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
        (show ((d - lam) ^ 2 * (d - lam) ^ 2) * oddPart σ f x₀ * evenPart σ f z₀ = 0 by
          linear_combination (d - lam) ^ 2 * h1 - hsq1 - hsq2)).resolve_right hz₀)).resolve_right
        hfox₀)
      rw [sq] at hm3; exact sub_eq_zero.mp (mul_self_eq_zero.mp hm3)
    rw [hdl0] at hgo_eq hho_eq; refine ⟨fun x y ↦ ?_, lam, ?_, ?_⟩
    · have h1 := heq15 x (σ y); rw [hσ y, hgo_eq, hho_eq] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [← evenPart_add_oddPart σ f (x * y), hfe_sq x y,
        show oddPart σ f (x * y) = 0 by linear_combination h1, add_zero]
    · rw [← evenPart_add_oddPart_fun σ g, hge_eq, hgo_eq, ← smul_add, evenPart_add_oddPart_fun]
    · rw [← evenPart_add_oddPart_fun σ h, hhe, hho_eq, ← smul_add, evenPart_add_oddPart_fun]
/-- **Theorem 4.1**: Let `S` be a semigroup with involutive automorphism `σ`.
A triple `(f, g, h)` solves with `evenPart σ h` proportional to `evenPart σ f`
and `evenPart σ f` vanishing on $S^2$ if and only if either `f = 0` and `h = 0`, or `f ≠ 0`
vanishes on $S^2$ and `g = -(lam ^ 2 / 2) • f`, `h = lam • f` for some `lam : ℂ`. -/
theorem thm_4_1 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) (f g h : S → ℂ) :
    (IsGenCosineSine σ f g h ∧ (∃ c : ℂ, evenPart σ h = c • evenPart σ f) ∧
      EqOnMulSquare (evenPart σ f)) ↔ IsThm41Form f g h := by
  constructor
  · rintro ⟨heq, ⟨lam, hhe⟩, hfe_sq⟩; by_cases hf0 : f = 0
    · refine Or.inl ⟨hf0, funext fun x ↦ ?_⟩; have h1 := heq x x; rw [hf0] at h1
      exact mul_self_eq_zero.mp (by simpa using h1.symm)
    · by_cases hfe0 : evenPart σ f = 0
      · obtain ⟨_, _, hf_sq, lam', hg_eq, hh_eq⟩ :=
          lem_3_4_odd_solution hσ heq hf0 ((evenPart_eq_zero_iff σ f).mp hfe0)
        exact Or.inr ⟨hf0, hf_sq, lam', hg_eq, hh_eq⟩
      · exact thm_4_1_of_evenPart_ne_zero hσ heq hf0 hfe0 hfe_sq hhe
  · rintro (⟨hf0, hh0⟩ | ⟨_, hf_sq, lam, hg_eq, hh_eq⟩)
    · refine ⟨fun x y ↦ by simp [hf0, hh0], ⟨0, by simp [hf0, hh0]⟩, fun x y ↦ by simp [hf0]⟩
    · refine ⟨fun x y ↦ ?_, ⟨lam, by rw [hh_eq, evenPart_smul]⟩, fun x y ↦ ?_⟩
      · rw [hf_sq x (σ y), hg_eq, hh_eq]; simp; ring
      · simp [evenPart_apply, hf_sq x y, hf_sq (σ x) (σ y)]
end Theorem41
section Theorem42
/-- The six solution families `(A)–(F)` of Theorem 4.2 for the generalized
cosine–sine functional equation when `evenPart σ h` is proportional to `evenPart σ f` and
`evenPart σ f` does not vanish identically on $S^2$. -/
@[expose] def IsThm42Form {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) : Prop :=
  (∃ (m k : S → ℂ) (lam mu rho eta : ℂ), IsSemigroupMultiplicative m ∧ m ≠ 0 ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ lam ^ 2 - 2 * mu ≠ 0 ∧ rho ≠ 0 ∧
    rho ^ 2 = -(1 / (4 * (lam ^ 2 - 2 * mu))) ∧
    (m = starMap σ m →
      (eta ^ 2 - 2 * lam * eta + 2 * mu = 0 ∧ eta ≠ 0) ∨ (eta = 0 ∧ mu = 0 ∧ lam ≠ 0)) ∧
    (m ≠ starMap σ m → k = 0) ∧ f = (1 / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) + k ∧
    g = (-(mu / (2 * (lam ^ 2 - 2 * mu)))) • (m + starMap σ m) +
      (lam * rho) • (m - starMap σ m) - (eta ^ 2 / 2) • k ∧
    h = (lam / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) - rho • (m - starMap σ m) + eta • k) ∨
  (∃ (χ₁ χ₂ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
    χ₁ ≠ χ₂ ∧ starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ c ≠ 0 ∧ f = (1 / (2 * c)) • (χ₁ - χ₂) ∧
    g = ((2 * c - lam ^ 2) / (4 * c)) • χ₁ + ((2 * c + lam ^ 2) / (4 * c)) • χ₂ ∧
    h = (lam / (2 * c)) • (χ₁ - χ₂)) ∨
  (∃ (χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ χ ≠ 0 ∧ starMap σ χ = χ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ f = φ ∧ g = χ - (lam ^ 2 / 2) • φ ∧ h = lam • φ) ∨
  (∃ (ψ χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
    IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ χ = χ ∧ starMap σ φ = -φ ∧ f = ψ ∧
    g = (-(lam ^ 2 / 2)) • ψ + χ + (Complex.I * lam) • φ ∧ h = lam • ψ - Complex.I • φ) ∨
  (∃ (χ χ₁ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative χ₁ ∧
    starMap σ χ = χ ∧ χ ≠ χ₁ ∧ starMap σ χ₁ ≠ χ₁ ∧ c ≠ 0 ∧
    f = (-2 * c ^ 2) • (χ₁ + starMap σ χ₁) + (4 * c ^ 2) • χ ∧
    g = ((1 + 4 * lam ^ 2 * c ^ 2) / 4) • (χ₁ + starMap σ χ₁) +
      ((1 - 4 * lam ^ 2 * c ^ 2) / 2) • χ - (lam * c) • (χ₁ - starMap σ χ₁) ∧
    h = (-2 * lam * c ^ 2) • (χ₁ + starMap σ χ₁) +
      (4 * lam * c ^ 2) • χ + c • (χ₁ - starMap σ χ₁)) ∨
  (∃ (ψ φ k : S → ℂ) (lam : ℂ), IsChiAdditive (0 : S → ℂ) φ ∧ φ ≠ 0 ∧
    IsCosineSineType (0 : S → ℂ) φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ φ = -φ ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ f = ψ + k ∧
    g = (-(lam ^ 2 / 2)) • ψ - (Complex.I * lam) • φ - (lam ^ 2 / 2) • k ∧
    h = lam • ψ + Complex.I • φ + lam • k)
/-- Definitional equality for `IsThm42Form`. -/
theorem isThm42Form_def {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm42Form σ f g h =
  ((∃ (m k : S → ℂ) (lam mu rho eta : ℂ), IsSemigroupMultiplicative m ∧ m ≠ 0 ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ lam ^ 2 - 2 * mu ≠ 0 ∧ rho ≠ 0 ∧
    rho ^ 2 = -(1 / (4 * (lam ^ 2 - 2 * mu))) ∧
    (m = starMap σ m →
      (eta ^ 2 - 2 * lam * eta + 2 * mu = 0 ∧ eta ≠ 0) ∨ (eta = 0 ∧ mu = 0 ∧ lam ≠ 0)) ∧
    (m ≠ starMap σ m → k = 0) ∧ f = (1 / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) + k ∧
    g = (-(mu / (2 * (lam ^ 2 - 2 * mu)))) • (m + starMap σ m) +
      (lam * rho) • (m - starMap σ m) - (eta ^ 2 / 2) • k ∧
    h = (lam / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) - rho • (m - starMap σ m) + eta • k) ∨
  (∃ (χ₁ χ₂ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
    χ₁ ≠ χ₂ ∧ starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ c ≠ 0 ∧ f = (1 / (2 * c)) • (χ₁ - χ₂) ∧
    g = ((2 * c - lam ^ 2) / (4 * c)) • χ₁ + ((2 * c + lam ^ 2) / (4 * c)) • χ₂ ∧
    h = (lam / (2 * c)) • (χ₁ - χ₂)) ∨
  (∃ (χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ χ ≠ 0 ∧ starMap σ χ = χ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ f = φ ∧ g = χ - (lam ^ 2 / 2) • φ ∧ h = lam • φ) ∨
  (∃ (ψ χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
    IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ χ = χ ∧ starMap σ φ = -φ ∧ f = ψ ∧
    g = (-(lam ^ 2 / 2)) • ψ + χ + (Complex.I * lam) • φ ∧ h = lam • ψ - Complex.I • φ) ∨
  (∃ (χ χ₁ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative χ₁ ∧
    starMap σ χ = χ ∧ χ ≠ χ₁ ∧ starMap σ χ₁ ≠ χ₁ ∧ c ≠ 0 ∧
    f = (-2 * c ^ 2) • (χ₁ + starMap σ χ₁) + (4 * c ^ 2) • χ ∧
    g = ((1 + 4 * lam ^ 2 * c ^ 2) / 4) • (χ₁ + starMap σ χ₁) +
      ((1 - 4 * lam ^ 2 * c ^ 2) / 2) • χ - (lam * c) • (χ₁ - starMap σ χ₁) ∧
    h = (-2 * lam * c ^ 2) • (χ₁ + starMap σ χ₁) +
      (4 * lam * c ^ 2) • χ + c • (χ₁ - starMap σ χ₁)) ∨
  (∃ (ψ φ k : S → ℂ) (lam : ℂ), IsChiAdditive (0 : S → ℂ) φ ∧ φ ≠ 0 ∧
    IsCosineSineType (0 : S → ℂ) φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ φ = -φ ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ f = ψ + k ∧
    g = (-(lam ^ 2 / 2)) • ψ - (Complex.I * lam) • φ - (lam ^ 2 / 2) • k ∧
    h = lam • ψ + Complex.I • φ + lam • k)) := rfl
/-- Characterization of `IsThm42Form`. -/
@[simp, grind =]
theorem isThm42Form_iff {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm42Form σ f g h ↔
  (∃ (m k : S → ℂ) (lam mu rho eta : ℂ), IsSemigroupMultiplicative m ∧ m ≠ 0 ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ lam ^ 2 - 2 * mu ≠ 0 ∧ rho ≠ 0 ∧
    rho ^ 2 = -(1 / (4 * (lam ^ 2 - 2 * mu))) ∧
    (m = starMap σ m →
      (eta ^ 2 - 2 * lam * eta + 2 * mu = 0 ∧ eta ≠ 0) ∨ (eta = 0 ∧ mu = 0 ∧ lam ≠ 0)) ∧
    (m ≠ starMap σ m → k = 0) ∧ f = (1 / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) + k ∧
    g = (-(mu / (2 * (lam ^ 2 - 2 * mu)))) • (m + starMap σ m) +
      (lam * rho) • (m - starMap σ m) - (eta ^ 2 / 2) • k ∧
    h = (lam / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) - rho • (m - starMap σ m) + eta • k) ∨
  (∃ (χ₁ χ₂ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
    χ₁ ≠ χ₂ ∧ starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ c ≠ 0 ∧ f = (1 / (2 * c)) • (χ₁ - χ₂) ∧
    g = ((2 * c - lam ^ 2) / (4 * c)) • χ₁ + ((2 * c + lam ^ 2) / (4 * c)) • χ₂ ∧
    h = (lam / (2 * c)) • (χ₁ - χ₂)) ∨
  (∃ (χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ χ ≠ 0 ∧ starMap σ χ = χ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ f = φ ∧ g = χ - (lam ^ 2 / 2) • φ ∧ h = lam • φ) ∨
  (∃ (ψ χ φ : S → ℂ) (lam : ℂ), IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
    IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ χ = χ ∧ starMap σ φ = -φ ∧ f = ψ ∧
    g = (-(lam ^ 2 / 2)) • ψ + χ + (Complex.I * lam) • φ ∧ h = lam • ψ - Complex.I • φ) ∨
  (∃ (χ χ₁ : S → ℂ) (lam c : ℂ), IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative χ₁ ∧
    starMap σ χ = χ ∧ χ ≠ χ₁ ∧ starMap σ χ₁ ≠ χ₁ ∧ c ≠ 0 ∧
    f = (-2 * c ^ 2) • (χ₁ + starMap σ χ₁) + (4 * c ^ 2) • χ ∧
    g = ((1 + 4 * lam ^ 2 * c ^ 2) / 4) • (χ₁ + starMap σ χ₁) +
      ((1 - 4 * lam ^ 2 * c ^ 2) / 2) • χ - (lam * c) • (χ₁ - starMap σ χ₁) ∧
    h = (-2 * lam * c ^ 2) • (χ₁ + starMap σ χ₁) +
      (4 * lam * c ^ 2) • χ + c • (χ₁ - starMap σ χ₁)) ∨
  (∃ (ψ φ k : S → ℂ) (lam : ℂ), IsChiAdditive (0 : S → ℂ) φ ∧ φ ≠ 0 ∧
    IsCosineSineType (0 : S → ℂ) φ ψ ∧ starMap σ ψ = ψ ∧ starMap σ φ = -φ ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ f = ψ + k ∧
    g = (-(lam ^ 2 / 2)) • ψ - (Complex.I * lam) • φ - (lam ^ 2 / 2) • k ∧
    h = lam • ψ + Complex.I • φ + lam • k) := Iff.rfl
private theorem exists_apply_ne_zero {α : Type*} {φ : α → ℂ} (h : φ ≠ 0) : ∃ x, φ x ≠ 0 :=
  Function.ne_iff.mp h
private theorem eq_of_even_odd_eq {S : Type*} (σ : S → S) {u e o : S → ℂ}
    (he : evenPart σ u = e) (ho : oddPart σ u = o) : u = e + o := by
  rw [← evenPart_add_oddPart_fun σ u, he, ho]
private theorem eq_evenPart_of_oddPart_eq_zero {S : Type*} (σ : S → S) {u : S → ℂ}
    (ho : oddPart σ u = 0) : u = evenPart σ u :=
  (evenPart_add_oddPart_fun σ u).symm.trans (by rw [ho, add_zero])
private theorem evenPart_sub {S : Type*} (σ : S → S) (f g : S → ℂ) :
    evenPart σ (f - g) = evenPart σ f - evenPart σ g := by
  ext x; simp only [evenPart_apply, Pi.sub_apply]; ring
private theorem evenPart_of_starMap_eq {S : Type*} {σ : S → S} {u : S → ℂ}
    (hu : starMap σ u = u) : evenPart σ u = u := (evenPart_eq_self_iff σ u).mpr (congrFun hu)
private theorem evenPart_of_starMap_neg {S : Type*} {σ : S → S} {u : S → ℂ}
    (hu : starMap σ u = -u) : evenPart σ u = 0 := (evenPart_eq_zero_iff σ u).mpr (congrFun hu)
private theorem starMap_add_starMap_even {S : Type*} {σ : S → S} (hσ : Function.Involutive σ)
    (m : S → ℂ) : starMap σ (m + starMap σ m) = m + starMap σ m := by ext x; simp [hσ x, add_comm]
private theorem starMap_eq_of_smul_sub_eq_zero {S : Type*} {σ : S → S} {c : ℂ} (hc : c ≠ 0)
    {u : S → ℂ} (h : ∀ x : S, c * (u (σ x) - u x) = 0) : starMap σ u = u :=
  funext fun x ↦ sub_eq_zero.mp ((mul_eq_zero.mp (h x)).resolve_left hc)
private theorem starMap_eq_neg_of_smul_add_eq_zero {S : Type*} {σ : S → S} {c : ℂ} (hc : c ≠ 0)
    {u : S → ℂ} (h : ∀ x : S, c * (u (σ x) + u x) = 0) : starMap σ u = -u :=
  funext fun x ↦ eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (h x)).resolve_left hc)
private theorem eq_zero_of_starMap_eq_and_neg {S : Type*} {σ : S → S} {u : S → ℂ}
    (he : starMap σ u = u) (ho : starMap σ u = -u) : u = 0 :=
  funext fun x ↦ (mul_eq_zero.mp (show (2 : ℂ) * u x = 0 by
    have h1 := congrFun he x; have h2 := congrFun ho x
    simp only [Pi.neg_apply] at h2; linear_combination h2 - h1)).resolve_left two_ne_zero
private theorem eq_zero_on_mul_of_starMap_neg {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    {μ : S → ℂ} (hμ : IsSemigroupMultiplicative μ) (hodd : starMap σ μ = -μ) (x y : S) :
    μ x * μ y = 0 := by
  have h1 : μ (σ (x * y)) = -μ (x * y) := congrFun hodd (x * y)
  have hx : μ (σ x) = -μ x := congrFun hodd x; have hy : μ (σ y) = -μ y := congrFun hodd y
  rw [map_mul, hμ (σ x) (σ y), hx, hy, hμ x y] at h1
  exact (mul_eq_zero.mp (show 2 * (μ x * μ y) = 0 by linear_combination h1)).resolve_left
    two_ne_zero
private theorem add_eq_add_of_isSemigroupMultiplicative_on_mul {S : Type*} [Semigroup S]
    {χ₁ χ₂ χ₃ χ₄ : S → ℂ} (h₁ : IsSemigroupMultiplicative χ₁) (h₂ : IsSemigroupMultiplicative χ₂)
    (h₃ : IsSemigroupMultiplicative χ₃) (h₄ : IsSemigroupMultiplicative χ₄) (hne : χ₁ ≠ χ₃)
    (heq : ∀ x y : S, χ₁ (x * y) + χ₂ (x * y) = χ₃ (x * y) + χ₄ (x * y)) :
    χ₁ = χ₄ ∧ χ₂ = χ₃ := by
  let S₂ := {z : S // ∃ x y : S, z = x * y}; let instS₂ : Semigroup S₂ :=
    { mul := fun a b ↦ ⟨a.1 * b.1, a.1, b.1, rfl⟩
      mul_assoc := fun _ _ _ ↦ Subtype.ext (mul_assoc _ _ _) }
  let r : (S → ℂ) → (S₂ → ℂ) := fun φ z ↦ φ z.1
  have hr : ∀ {φ : S → ℂ}, IsSemigroupMultiplicative φ → IsSemigroupMultiplicative (r φ) :=
    fun hφ a b ↦ hφ a.1 b.1
  have hne' : r χ₁ ≠ r χ₃ := fun h13 ↦
    hne (eq_of_isSemigroupMultiplicative_eq_on_mul h₁ h₃ fun x y ↦ congrFun h13 ⟨x * y, x, y, rfl⟩)
  obtain ⟨h14, h23⟩ := (@add_eq_add_of_isSemigroupMultiplicative S₂ ℂ instS₂ _ _ (r χ₁) (r χ₂)
    (r χ₃) (r χ₄) (hr h₁) (hr h₂) (hr h₃) (hr h₄)
    (by rintro ⟨_, x, y, rfl⟩; exact heq x y)).resolve_left (fun h13 ↦ hne' h13.1)
  exact ⟨eq_of_isSemigroupMultiplicative_eq_on_mul h₁ h₄ fun x y ↦ congrFun h14 ⟨x * y, x, y, rfl⟩,
    eq_of_isSemigroupMultiplicative_eq_on_mul h₂ h₃ fun x y ↦ congrFun h23 ⟨x * y, x, y, rfl⟩⟩
private theorem not_eqOnMulSquare_of_isCosineSineType {S : Type*} [Semigroup S]
    {χ φ ψ : S → ℂ} (hχ : IsSemigroupMultiplicative χ) (hφ : IsChiAdditive χ φ)
    (hφ_ne : φ ≠ 0) (htype : IsCosineSineType χ φ ψ) : ¬EqOnMulSquare ψ := by
  intro hsq; obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hφ_ne
  have h00 : 2 * ψ x₀ * χ x₀ + φ x₀ ^ 2 = 0 := by
    have h1 := hsq x₀ x₀; rw [htype.2 x₀ x₀] at h1; linear_combination h1
  have hχx₀ : χ x₀ ≠ 0 := fun hχ0 ↦ by
    rw [hχ0, mul_zero, zero_add, sq] at h00; exact hx₀ (mul_self_eq_zero.mp h00)
  let b : ℂ := -(φ x₀ / χ x₀)
  have hb_mul : b * χ x₀ = -φ x₀ := by dsimp only [b]; field_simp [hχx₀]
  have h2ψ : 2 * ψ x₀ = -(b ^ 2 * χ x₀) := mul_left_cancel₀ hχx₀ (by
    calc χ x₀ * (2 * ψ x₀) = -((-φ x₀) * (-φ x₀)) := by linear_combination h00
      _ = -((b * χ x₀) * (b * χ x₀)) := by rw [hb_mul]
      _ = χ x₀ * (-(b ^ 2 * χ x₀)) := by ring)
  have hψ_eq : ∀ y : S, ψ y = (b ^ 2 / 2) * χ y + b * φ y := fun y ↦ mul_left_cancel₀
    (mul_ne_zero two_ne_zero hχx₀) (by
      have h1 := hsq x₀ y; rw [htype.2 x₀ y] at h1
      calc (2 * χ x₀) * ψ y = -(2 * ψ x₀) * χ y - 2 * φ x₀ * φ y := by linear_combination 2 * h1
        _ = (b ^ 2 * χ x₀) * χ y + 2 * (b * χ x₀) * φ y := by rw [h2ψ, hb_mul]; ring
        _ = (2 * χ x₀) * ((b ^ 2 / 2) * χ y + b * φ y) := by ring)
  have hφ_eq : ∀ x : S, φ x = -b * χ x := fun x ↦ by
    have h1 := hsq x x; rw [htype.2 x x, hψ_eq x] at h1; linear_combination mul_self_eq_zero.mp
      (show (b * χ x + φ x) * (b * χ x + φ x) = 0 by linear_combination h1)
  have hb0 : b = 0 := by
    have h1 := hφ.apply_mul x₀ x₀; rw [hφ_eq (x₀ * x₀), hφ_eq x₀, hχ x₀ x₀] at h1
    exact (mul_eq_zero.mp (show b * (χ x₀ * χ x₀) = 0 by linear_combination h1)).resolve_right
      (mul_ne_zero hχx₀ hχx₀)
  have h0 := hφ_eq x₀; rw [hb0, neg_zero, zero_mul] at h0; exact hx₀ h0
private theorem thm_4_2_converse {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (hform : IsThm42Form σ f g h) :
    IsGenCosineSine σ f g h ∧
      (∃ c : ℂ, evenPart σ h = c • evenPart σ f) ∧ ¬EqOnMulSquare (evenPart σ f) := by
  have h_even_prop : ∀ {lam : ℂ}, starMap σ (h - lam • f) = -(h - lam • f) →
      evenPart σ h = lam • evenPart σ f := fun {lam} hodd ↦ by
    have h0 := evenPart_of_starMap_neg hodd
    rw [evenPart_sub, evenPart_smul, sub_eq_zero] at h0; exact h0
  rcases hform with
    ⟨m, k, lam, mu, rho, eta, hm, hm0, hk_odd, hk_add, hD, hrho0, hrho2, hm_eq, hm_ne, hf, hg,
      hh⟩ |
    ⟨χ₁, χ₂, lam, c, hχ₁, hχ₂, h12, hs1, hs2, hc0, hf, hg, hh⟩ |
    ⟨χ, φ, lam, hχ, hχ0, hsχ, hφ, hφ0, hsφ, hf, hg, hh⟩ |
    ⟨ψ, χ, φ, lam, hχ, hφ, hφ0, htype, hsψ, hsχ, hsφ, hf, hg, hh⟩ |
    ⟨χ, χ₁, lam, c, hχ, hχ₁, hsχ, hχ1, hsχ1, hc0, hf, hg, hh⟩ |
    ⟨ψ, φ, k, lam, hφ, hφ0, htype, hsψ, hsφ, hk_odd, hk_add, hf, hg, hh⟩
  · have hk_sq := (isChiAdditive_zero_iff_eq_zero_on_mul k).mp hk_add
    have hke : evenPart σ k = 0 := (evenPart_eq_zero_iff σ k).mpr hk_odd
    have hfe : evenPart σ f = (1 / (2 * (lam ^ 2 - 2 * mu))) • (m + starMap σ m) := by
      rw [hf, evenPart_add, evenPart_smul,
        evenPart_of_starMap_eq (starMap_add_starMap_even hσ m), hke, add_zero]
    refine ⟨fun x y ↦ ?_, ⟨lam, h_even_prop (funext fun x ↦ ?_)⟩, fun hsq ↦ ?_⟩
    · rw [hf, hg, hh]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        starMap_apply, hk_sq x (σ y), add_zero, map_mul, hσ y, hm x (σ y), hm (σ x) y]
      have hk_quad : (eta ^ 2 - 2 * lam * eta + 2 * mu) * k y = 0 ∧
          (eta ^ 2 - 2 * lam * eta + 2 * mu) * k x = 0 := by
        by_cases hmeq : m = starMap σ m
        · rcases hm_eq hmeq with ⟨hq, _⟩ | ⟨heta, hmu, _⟩
          · simp [hq]
          · simp [heta, hmu]
        · simp [hm_ne hmeq]
      have hk_anti : (m x - m (σ x)) * k y = 0 ∧ k x * (m y - m (σ y)) = 0 := by
        by_cases hmeq : m = starMap σ m
        · simp [congrFun hmeq x, congrFun hmeq y]
        · simp [hm_ne hmeq]
      field_simp [mul_ne_zero two_ne_zero hD]
      generalize hD_v : lam ^ 2 - 2 * mu = D at hD hrho2 ⊢
      have hrho2' : (4 * D) * rho ^ 2 = -1 := by
        have h1_4D := mul_one_div_cancel (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hD)
        linear_combination (4 * D) * hrho2 - h1_4D
      linear_combination -(m x + m (σ x)) * (m y + m (σ y)) * hD_v -
        D * (m x - m (σ x)) * (m y - m (σ y)) * hrho2' +
        D * (m x + m (σ x)) * hk_quad.1 + D * (m y + m (σ y)) * hk_quad.2 +
        4 * D ^ 2 * rho * (eta - lam) * (hk_anti.1 + hk_anti.2)
    · rw [hf, hh]; simp only [starMap_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul, hσ x, hk_odd x]; ring
    · obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hm0
      have hsum0 : ∀ x y : S, m x * m y + m (σ x) * m (σ y) = 0 := fun x y ↦ by
        have h1 := hsq x y; rw [hfe] at h1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          starMap_apply, map_mul, hm x y, hm (σ x) (σ y)] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hD))
      have hmσx₀ : m (σ x₀) = 0 := by
        have h1 := hsum0 x₀ (σ x₀); rw [hσ x₀] at h1
        exact (mul_eq_zero.mp (show (2 * m x₀) * m (σ x₀) = 0 by
          linear_combination h1)).resolve_left (mul_ne_zero two_ne_zero hx₀)
      have h1 := hsum0 x₀ x₀; rw [hmσx₀, mul_zero, add_zero] at h1
      exact hx₀ (mul_self_eq_zero.mp h1)
  · have hfe : evenPart σ f = (1 / (2 * c)) • (χ₁ - χ₂) := by
      rw [hf, evenPart_smul, evenPart_sub, evenPart_of_starMap_eq hs1, evenPart_of_starMap_eq hs2]
    refine ⟨fun x y ↦ ?_, ⟨lam, h_even_prop (funext fun x ↦ ?_)⟩, fun hsq ↦ ?_⟩
    · have s1 : χ₁ (σ y) = χ₁ y := congrFun hs1 y; have s2 : χ₂ (σ y) = χ₂ y := congrFun hs2 y
      rw [hf, hg, hh]; simp [hχ₁ x (σ y), hχ₂ x (σ y), s1, s2]
      field_simp [mul_ne_zero two_ne_zero hc0, mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hc0]; ring
    · rw [hf, hh]; simp; field_simp [mul_ne_zero two_ne_zero hc0]; ring
    · exact h12 (eq_of_isSemigroupMultiplicative_eq_on_mul hχ₁ hχ₂ fun x y ↦ by
        have h1 := hsq x y; rw [hfe] at h1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
          (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hc0))))
  · have hfe : evenPart σ f = φ := by rw [hf, evenPart_of_starMap_eq hsφ]
    refine ⟨fun x y ↦ ?_, ⟨lam, by rw [hfe, hh, evenPart_smul, evenPart_of_starMap_eq hsφ]⟩,
      fun hsq ↦ ?_⟩
    · have sχ : χ (σ y) = χ y := congrFun hsχ y; have sφ : φ (σ y) = φ y := congrFun hsφ y
      rw [hf, hg, hh]; simp [hφ.apply_mul x (σ y), sχ, sφ]; ring
    · rcases eq_zero_of_mul_add_mul_symm_eq_zero (fun x y ↦ by
        have h1 := hsq x y; rw [hfe, hφ.apply_mul x y] at h1; exact h1) with h0 | h1
      · exact hφ0 h0
      · exact hχ0 h1
  · have hfe : evenPart σ f = ψ := by rw [hf, evenPart_of_starMap_eq hsψ]
    refine ⟨fun x y ↦ ?_, ⟨lam, h_even_prop (funext fun x ↦ ?_)⟩, ?_⟩
    · have sφ : φ (σ y) = -φ y := congrFun hsφ y
      have sχ : χ (σ y) = χ y := congrFun hsχ y; have sψ : ψ (σ y) = ψ y := congrFun hsψ y
      rw [hf, hg, hh]; simp [htype.2 x (σ y), sφ, sχ, sψ]
      have hI2 := Complex.I_sq; linear_combination -(φ x * φ y) * hI2
    · have sφ : φ (σ x) = -φ x := congrFun hsφ x; rw [hf, hh]; simp [sφ]
    · rw [hfe]; exact not_eqOnMulSquare_of_isCosineSineType hχ hφ hφ0 htype
  · have hfe : evenPart σ f = (-2 * c ^ 2) • (χ₁ + starMap σ χ₁) + (4 * c ^ 2) • χ := by
      rw [hf, evenPart_add, evenPart_smul, evenPart_smul,
        evenPart_of_starMap_eq (starMap_add_starMap_even hσ χ₁), evenPart_of_starMap_eq hsχ]
    refine ⟨fun x y ↦ ?_, ⟨lam, h_even_prop (funext fun x ↦ ?_)⟩, fun hsq ↦ ?_⟩
    · have sχ : χ (σ y) = χ y := congrFun hsχ y
      rw [hf, hg, hh]; simp [map_mul, hσ y, hχ₁ x (σ y), hχ₁ (σ x) y, hχ x (σ y), sχ]; ring
    · rw [hf, hh]; simp [hσ x]; ring
    · refine hχ1 (add_eq_add_of_isSemigroupMultiplicative_on_mul
        hχ₁ (IsSemigroupMultiplicative.starMap (σ := σ) hχ₁) hχ hχ hχ1.symm fun x y ↦ ?_).1.symm
      have h1 := hsq x y; rw [hfe] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at h1 ⊢
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (-2 * c ^ 2) *
        (χ₁ (x * y) + χ₁ (σ (x * y)) - (χ (x * y) + χ (x * y))) = 0 by
          linear_combination h1)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)))
  · have hke : evenPart σ k = 0 := (evenPart_eq_zero_iff σ k).mpr hk_odd
    have hk_sq := (isChiAdditive_zero_iff_eq_zero_on_mul k).mp hk_add
    have hψ_sq : ∀ x y : S, ψ (x * y) = φ x * φ y := fun x y ↦ by
      have h1 := htype.2 x y
      simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add] at h1; exact h1
    have hfe : evenPart σ f = ψ := by
      rw [hf, evenPart_add, evenPart_of_starMap_eq hsψ, hke, add_zero]
    refine ⟨fun x y ↦ ?_, ⟨lam, h_even_prop (funext fun x ↦ ?_)⟩, fun hsq ↦ ?_⟩
    · have sφ : φ (σ y) = -φ y := congrFun hsφ y
      rw [hf, hg, hh]; simp [hψ_sq x (σ y), hk_sq x (σ y), sφ]
      have hI2 := Complex.I_sq; linear_combination -(φ x * φ y) * hI2
    · have sφ : φ (σ x) = -φ x := congrFun hsφ x; rw [hf, hh]; simp [sφ]
    · obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hφ0
      have h1 := hsq x₀ x₀; rw [hfe, hψ_sq x₀ x₀] at h1; exact hx₀ (mul_self_eq_zero.mp h1)
private theorem eq_zero_of_isSemigroupMultiplicative_fin {S : Type*} [Semigroup S] {n : ℕ}
    {χ : Fin n → S → ℂ} (hpair : ∀ i j, i ≠ j → χ i ≠ χ j)
    (hmul : ∀ i, IsSemigroupMultiplicative (χ i)) (hne : ∀ i, χ i ≠ 0)
    {a : Fin n → ℂ} (heq : ∑ i, a i • χ i = 0) (i : Fin n) : a i = 0 := by
  have hli : LinearIndependent ℂ χ := linearIndependent_isSemigroupMultiplicative
    (fun _ _ hij ↦ by_contra fun hne' ↦ hpair _ _ hne' hij) hmul hne
  exact linearIndependent_iff'.mp hli Finset.univ a heq i (Finset.mem_univ i)
private theorem eq_zero_of_isSemigroupMultiplicative_pair {S : Type*} [Semigroup S]
    {χ₁ χ₂ : S → ℂ} (h₁ : IsSemigroupMultiplicative χ₁) (h₂ : IsSemigroupMultiplicative χ₂)
    (h₁_ne : χ₁ ≠ 0) (h₂_ne : χ₂ ≠ 0) (h12 : χ₁ ≠ χ₂) {a b : ℂ}
    (heq : a • χ₁ + b • χ₂ = 0) : a = 0 ∧ b = 0 := by
  have h0 := eq_zero_of_isSemigroupMultiplicative_fin (χ := ![χ₁, χ₂]) (a := ![a, b])
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [ne_comm])
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_two]; simpa using heq)
  exact ⟨h0 0, h0 1⟩
private theorem eq_zero_of_isSemigroupMultiplicative_triple {S : Type*} [Semigroup S]
    {χ₁ χ₂ χ₃ : S → ℂ} (h₁ : IsSemigroupMultiplicative χ₁)
    (h₂ : IsSemigroupMultiplicative χ₂) (h₃ : IsSemigroupMultiplicative χ₃)
    (h₁_ne : χ₁ ≠ 0) (h₂_ne : χ₂ ≠ 0) (h₃_ne : χ₃ ≠ 0)
    (h12 : χ₁ ≠ χ₂) (h13 : χ₁ ≠ χ₃) (h23 : χ₂ ≠ χ₃) {a b c : ℂ}
    (heq : a • χ₁ + b • χ₂ + c • χ₃ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := eq_zero_of_isSemigroupMultiplicative_fin (χ := ![χ₁, χ₂, χ₃]) (a := ![a, b, c])
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [ne_comm])
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_three]; simpa [add_assoc] using heq)
  exact ⟨h0 0, h0 1, h0 2⟩
private theorem starMap_zero {S : Type*} (σ : S → S) : starMap σ (0 : S → ℂ) = 0 := rfl
private theorem starMap_injective {S : Type*} {σ : S → S} (hσ : Function.Involutive σ) :
    Function.Injective (starMap σ : (S → ℂ) → S → ℂ) := fun _ _ h ↦ by
  have h' := congrArg (starMap σ) h; rwa [starMap_starMap hσ, starMap_starMap hσ] at h'
private theorem thm_4_2_branchE_of_FGH {S : Type*} [Mul S] {σ : S → S}
    {f g h F₀ G₀ H₀ χ χ₁ : S → ℂ} {lam c : ℂ}
    (hχ : IsSemigroupMultiplicative χ) (hχ₁ : IsSemigroupMultiplicative χ₁)
    (hsχ : starMap σ χ = χ) (hχ1 : χ ≠ χ₁) (hsχ1 : starMap σ χ₁ ≠ χ₁) (hc0 : c ≠ 0)
    (hf_eq : f = F₀) (hg_eq : g = (-(lam ^ 2 / 2)) • F₀ + G₀ + (Complex.I * lam) • H₀)
    (hh_eq : h = lam • F₀ - Complex.I • H₀)
    (hF₀ : F₀ = (-2 * c ^ 2) • (χ₁ + starMap σ χ₁) + (4 * c ^ 2) • χ)
    (hG₀ : G₀ = (1 / 4 : ℂ) • (χ₁ + starMap σ χ₁) + (1 / 2 : ℂ) • χ)
    (hH₀ : H₀ = (Complex.I * c) • (χ₁ - starMap σ χ₁)) : IsThm42Form σ f g h := by
  right; right; right; right; left
  refine ⟨χ, χ₁, lam, c, hχ, hχ₁, hsχ, hχ1, hsχ1, hc0, hf_eq.trans hF₀, ?_, ?_⟩
  · ext x; rw [hg_eq, hF₀, hG₀, hH₀]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply]
    have hI2 := Complex.I_sq; linear_combination (lam * c * (χ₁ x - χ₁ (σ x))) * hI2
  · ext x; rw [hh_eq, hF₀, hH₀]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply]
    have hI2 := Complex.I_sq; linear_combination (-c * (χ₁ x - χ₁ (σ x))) * hI2
private theorem even_sum_two_multiplicative {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {ψ₁ ψ₂ : S → ℂ} {a₁ a₂ : ℂ}
    (h₁ : IsSemigroupMultiplicative ψ₁) (h₂ : IsSemigroupMultiplicative ψ₂)
    (h₁_ne : ψ₁ ≠ 0) (h₂_ne : ψ₂ ≠ 0) (h12 : ψ₁ ≠ ψ₂) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (heven : starMap σ (a₁ • ψ₁ + a₂ • ψ₂) = a₁ • ψ₁ + a₂ • ψ₂) :
    (starMap σ ψ₁ = ψ₁ ∧ starMap σ ψ₂ = ψ₂) ∨
    (starMap σ ψ₁ = ψ₂ ∧ starMap σ ψ₂ = ψ₁ ∧ a₁ = a₂) := by classical
  have hs1_ne : starMap σ ψ₁ ≠ 0 := fun h0 ↦ h₁_ne (starMap_injective hσ (h0.trans rfl))
  have hs2_ne : starMap σ ψ₂ ≠ 0 := fun h0 ↦ h₂_ne (starMap_injective hσ (h0.trans rfl))
  have hcomb : a₁ • starMap σ ψ₁ + a₂ • starMap σ ψ₂ + ((-a₁) • ψ₁ + (-a₂) • ψ₂) = 0 :=
    funext fun x ↦ by
      have hx := congrFun heven x; simp at hx ⊢; linear_combination hx
  by_cases h11 : starMap σ ψ₁ = ψ₁
  · left; refine ⟨h11, ?_⟩; by_contra h22
    exact ha₂ (eq_zero_of_isSemigroupMultiplicative_pair (a := a₂) (b := -a₂)
      (IsSemigroupMultiplicative.starMap h₂) h₂ hs2_ne h₂_ne h22 (funext fun x ↦ by
        have hx := congrFun hcomb x; rw [h11] at hx; simp at hx ⊢; linear_combination hx)).1
  · by_cases h12' : starMap σ ψ₁ = ψ₂
    · right
      have h21' : starMap σ ψ₂ = ψ₁ := starMap_injective hσ (by rw [h12', starMap_starMap hσ])
      refine ⟨h12', h21', sub_eq_zero.mp (eq_zero_of_isSemigroupMultiplicative_pair
        (a := a₁ - a₂) (b := a₂ - a₁) h₁ h₂ h₁_ne h₂_ne h12 (funext fun x ↦ by
          have hx := congrFun hcomb x; rw [h12', h21'] at hx; simp at hx ⊢
          linear_combination -hx)).1⟩
    · exfalso
      have hs12 : starMap σ ψ₁ ≠ starMap σ ψ₂ := fun h0 ↦ h12 (starMap_injective hσ h0)
      by_cases h22 : starMap σ ψ₂ = ψ₂
      · exact ha₁ (eq_zero_of_isSemigroupMultiplicative_pair (a := a₁) (b := -a₁)
          (IsSemigroupMultiplicative.starMap h₁) h₁ hs1_ne h₁_ne h11 (funext fun x ↦ by
            have hx := congrFun hcomb x; rw [h22] at hx; simp at hx ⊢; linear_combination hx)).1
      · by_cases h21 : starMap σ ψ₂ = ψ₁
        · exact h12' (starMap_injective hσ (by rw [h21, starMap_starMap hσ]))
        · exact ha₁ (eq_zero_of_isSemigroupMultiplicative_fin
            (χ := ![starMap σ ψ₁, starMap σ ψ₂, ψ₁, ψ₂]) (a := ![a₁, a₂, -a₁, -a₂])
            (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [hs12.symm, h12.symm, Ne.symm])
            (fun i ↦ by fin_cases i <;> first | exact IsSemigroupMultiplicative.starMap h₁ |
                exact IsSemigroupMultiplicative.starMap h₂ | assumption)
            (fun i ↦ by fin_cases i <;> assumption)
            (by rw [Fin.sum_univ_four]; simpa [add_assoc] using hcomb) 0)
private theorem eq_zero_of_smul_sub_eq_zero {α : Type*} {u v : α → ℂ} (huv : u ≠ v)
    {c : ℂ} (heq : c • u - c • v = 0) : c = 0 := by
  by_contra hc; apply huv; ext x; have hx := congrFun heq x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show c * (u x - v x) = 0 by
    linear_combination hx)).resolve_left hc)
private theorem even_sum_three_multiplicative {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {ψ₁ ψ₂ ψ₃ : S → ℂ} {a₁ a₂ a₃ : ℂ}
    (h₁ : IsSemigroupMultiplicative ψ₁) (h₂ : IsSemigroupMultiplicative ψ₂)
    (h₃ : IsSemigroupMultiplicative ψ₃) (h₁_ne : ψ₁ ≠ 0) (h₂_ne : ψ₂ ≠ 0) (h₃_ne : ψ₃ ≠ 0)
    (h12 : ψ₁ ≠ ψ₂) (h13 : ψ₁ ≠ ψ₃) (h23 : ψ₂ ≠ ψ₃) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (heven : starMap σ (a₁ • ψ₁ + a₂ • ψ₂ + a₃ • ψ₃) = a₁ • ψ₁ + a₂ • ψ₂ + a₃ • ψ₃) :
    (starMap σ ψ₁ = ψ₁ ∧ starMap σ ψ₂ = ψ₂ ∧ starMap σ ψ₃ = ψ₃) ∨
    (starMap σ ψ₁ = ψ₂ ∧ starMap σ ψ₂ = ψ₁ ∧ starMap σ ψ₃ = ψ₃ ∧ a₁ = a₂) ∨
    (starMap σ ψ₁ = ψ₃ ∧ starMap σ ψ₃ = ψ₁ ∧ starMap σ ψ₂ = ψ₂ ∧ a₁ = a₃) ∨
    (starMap σ ψ₂ = ψ₃ ∧ starMap σ ψ₃ = ψ₂ ∧ starMap σ ψ₁ = ψ₁ ∧ a₂ = a₃) := by classical
  have h_fixed : ∀ {φ₁ φ₂ φ₃ : S → ℂ} {b₁ b₂ b₃ : ℂ},
      IsSemigroupMultiplicative φ₁ → IsSemigroupMultiplicative φ₂ →
      φ₁ ≠ 0 → φ₂ ≠ 0 → φ₁ ≠ φ₂ → b₁ ≠ 0 → b₂ ≠ 0 →
      starMap σ (b₁ • φ₁ + b₂ • φ₂ + b₃ • φ₃) = b₁ • φ₁ + b₂ • φ₂ + b₃ • φ₃ →
      starMap σ φ₃ = φ₃ → (starMap σ φ₁ = φ₁ ∧ starMap σ φ₂ = φ₂) ∨
        (starMap σ φ₁ = φ₂ ∧ starMap σ φ₂ = φ₁ ∧ b₁ = b₂) :=
    fun {φ₁ φ₂ φ₃} {b₁ b₂ b₃} hφ₁ hφ₂ hφ10 hφ20 hφ12 hb1 hb2 hev h3 ↦
      even_sum_two_multiplicative hσ hφ₁ hφ₂ hφ10 hφ20 hφ12 hb1 hb2 (funext fun x ↦ by
        have hx := congrFun hev x; have h3x : φ₃ (σ x) = φ₃ x := congrFun h3 x
        simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3x] at hx ⊢
        linear_combination hx)
  by_cases h33 : starMap σ ψ₃ = ψ₃
  · rcases h_fixed h₁ h₂ h₁_ne h₂_ne h12 ha₁ ha₂ heven h33 with h | ⟨h1, h2, ha⟩
    · exact Or.inl ⟨h.1, h.2, h33⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h33, ha⟩)
  · by_cases h11 : starMap σ ψ₁ = ψ₁
    · rcases h_fixed (b₁ := a₂) (b₂ := a₃) (b₃ := a₁) h₂ h₃ h₂_ne h₃_ne h23 ha₂ ha₃
        (funext fun x ↦ by
          have hx := congrFun heven x
          simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
          linear_combination hx) h11 with ⟨_, h33'⟩ | ⟨h1, h2, ha⟩
      · exact absurd h33' h33
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h11, ha⟩))
    · by_cases h22 : starMap σ ψ₂ = ψ₂
      · rcases h_fixed (b₁ := a₁) (b₂ := a₃) (b₃ := a₂) h₁ h₃ h₁_ne h₃_ne h13 ha₁ ha₃
          (funext fun x ↦ by
            have hx := congrFun heven x
            simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
            linear_combination hx) h22 with ⟨_, h33'⟩ | ⟨h1, h2, ha⟩
        · exact absurd h33' h33
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h22, ha⟩))
      · exfalso
        let P : Type _ := {u : S → ℂ // IsSemigroupMultiplicative u ∧ u ≠ 0}
        have hliP : LinearIndependent ℂ (fun p : P ↦ p.1) :=
          linearIndependent_isSemigroupMultiplicative Subtype.val_injective
            (fun p ↦ p.2.1) (fun p ↦ p.2.2)
        have hne0 : ∀ {u : S → ℂ}, u ≠ 0 → starMap σ u ≠ 0 :=
          fun hu h0 ↦ hu (starMap_injective hσ (h0.trans rfl))
        let p₁ : P := ⟨ψ₁, h₁, h₁_ne⟩; let p₂ : P := ⟨ψ₂, h₂, h₂_ne⟩; let p₃ : P := ⟨ψ₃, h₃, h₃_ne⟩
        let q₁ : P := ⟨starMap σ ψ₁, IsSemigroupMultiplicative.starMap h₁, hne0 h₁_ne⟩
        let q₂ : P := ⟨starMap σ ψ₂, IsSemigroupMultiplicative.starMap h₂, hne0 h₂_ne⟩
        let q₃ : P := ⟨starMap σ ψ₃, IsSemigroupMultiplicative.starMap h₃, hne0 h₃_ne⟩
        let s : Finset P := {p₁, p₂, p₃, q₁, q₂, q₃}
        let g : P → ℂ := fun u ↦ (if u = q₁ then a₁ else 0) + (if u = q₂ then a₂ else 0) +
          (if u = q₃ then a₃ else 0) - (if u = p₁ then a₁ else 0) -
          (if u = p₂ then a₂ else 0) - (if u = p₃ then a₃ else 0)
        have hsum : ∑ u ∈ s, g u • u.1 = 0 := funext fun x ↦ by
          have hpt : ∀ (p : P) (c : ℂ), p ∈ s →
              ∑ u ∈ s, (if u = p then c else 0) * u.1 x = c * p.1 x := fun p c hp ↦ by
            rw [Finset.sum_eq_single p (fun u _ hne ↦ by simp [hne]) (fun hn ↦ absurd hp hn)]; simp
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, add_mul,
            sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpt p₁ a₁ (by simp [s]),
            hpt p₂ a₂ (by simp [s]), hpt p₃ a₃ (by simp [s]), hpt q₁ a₁ (by simp [s]),
            hpt q₂ a₂ (by simp [s]), hpt q₃ a₃ (by simp [s])]
          have hx := congrFun heven x; simp only [starMap_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, p₁, p₂, p₃, q₁, q₂, q₃] at hx ⊢; linear_combination hx
        have hg0 := linearIndependent_iff'.mp hliP s g hsum
        have hsym : ∀ {u v : S → ℂ}, starMap σ u = v → starMap σ v = u :=
          fun h0 ↦ starMap_injective hσ (by rw [h0, starMap_starMap hσ])
        have hq1_ne_q2 : q₁ ≠ q₂ := fun h0 ↦ h12 (starMap_injective hσ (congrArg Subtype.val h0))
        have hq1_ne_q3 : q₁ ≠ q₃ := fun h0 ↦ h13 (starMap_injective hσ (congrArg Subtype.val h0))
        have hq2_ne_q3 : q₂ ≠ q₃ := fun h0 ↦ h23 (starMap_injective hσ (congrArg Subtype.val h0))
        by_cases h12' : starMap σ ψ₁ = ψ₂
        · have h0 := hg0 q₃ (by simp [s]); simp only [g, hq1_ne_q3.symm, hq2_ne_q3.symm,
            show q₃ ≠ p₁ from fun h0 ↦ h23.symm ((hsym (congrArg Subtype.val h0)).symm.trans h12'),
            show q₃ ≠ p₂ from fun h0 ↦
              h13.symm (starMap_injective hσ ((congrArg Subtype.val h0).trans h12'.symm)),
            show q₃ ≠ p₃ from fun h0 ↦ h33 (congrArg Subtype.val h0),
            ite_true, ite_false, add_zero, zero_add, sub_zero] at h0; exact ha₃ h0
        · by_cases h13' : starMap σ ψ₁ = ψ₃
          · have h0 := hg0 q₂ (by simp [s]); simp only [g, hq1_ne_q2.symm, hq2_ne_q3,
              show q₂ ≠ p₁ from fun h0 ↦
                h23 ((hsym (congrArg Subtype.val h0 : starMap σ ψ₂ = ψ₁)).symm.trans h13'),
              show q₂ ≠ p₂ from fun h0 ↦ h22 (congrArg Subtype.val h0),
              show q₂ ≠ p₃ from fun h0 ↦
                h12 (starMap_injective hσ (h13'.trans (congrArg Subtype.val h0).symm)),
              ite_true, ite_false, add_zero, zero_add, sub_zero] at h0; exact ha₂ h0
          · have h0 := hg0 q₁ (by simp [s]); simp only [g, hq1_ne_q2, hq1_ne_q3,
              show q₁ ≠ p₁ from fun h0 ↦ h11 (congrArg Subtype.val h0),
              show q₁ ≠ p₂ from fun h0 ↦ h12' (congrArg Subtype.val h0),
              show q₁ ≠ p₃ from fun h0 ↦ h13' (congrArg Subtype.val h0),
              ite_true, ite_false, add_zero, sub_zero] at h0; exact ha₁ h0
private theorem not_isChiAdditive_smul_sub_multiplicative {S : Type*} [Semigroup S]
    {χ φ u v : S → ℂ} {k : ℂ} (hφ : IsChiAdditive χ φ) (hφ_ne : φ ≠ 0)
    (hu : IsSemigroupMultiplicative u) (hv : IsSemigroupMultiplicative v) (huv : u ≠ v)
    (hcomb : φ = k • (u - v)) : False := by classical
  refine hφ_ne (prop_3_1 hφ ({u, v} : Finset (S → ℂ))
    (fun ψ ↦ (if ψ = u then k else 0) + (if ψ = v then -k else 0)) (fun ψ ↦ ψ)
    (fun ψ hψ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
      rcases hψ with rfl | rfl <;> assumption)
    (fun x ↦ by
      rw [congrFun hcomb x]; simp only [Finset.sum_pair huv, ite_true, ite_false, huv,
        huv.symm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring))
private theorem thm_4_2_caseA2_case4 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h F₀ G₀ H₀ χ₁ χ₂ χ₃ : S → ℂ} {lam α lam' ρ δ : ℂ}
    (hsF₀ : starMap σ F₀ = F₀) (hsG₀ : starMap σ G₀ = G₀) (hsH₀ : starMap σ H₀ = -H₀)
    (hH₀_ne : H₀ ≠ 0) (hf_eq : f = F₀)
    (hg_eq : g = (-(lam ^ 2 / 2)) • F₀ + G₀ + (Complex.I * lam) • H₀)
    (hh_eq : h = lam • F₀ - Complex.I • H₀)
    (hχ₁ : IsSemigroupMultiplicative χ₁) (hχ₂ : IsSemigroupMultiplicative χ₂)
    (hχ₃ : IsSemigroupMultiplicative χ₃) (h12 : χ₁ ≠ χ₂) (h13 : χ₁ ≠ χ₃) (h23 : χ₂ ≠ χ₃)
    (hα : α ≠ 0) (hlam' : lam' ≠ 0) (hρ : ρ ≠ 0) (hparam : 2 * α * lam' ^ 2 * ρ * (2 - ρ) = 1)
    (hF₀ : F₀ = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃)
    (hG₀ : G₀ = (-(1 / 2 * δ ^ 2)) • F₀ +
      ((1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃) +
      δ • ((1 / (2 * lam')) • χ₁ - (1 / (2 * lam')) • χ₂))
    (hH₀ : H₀ = (-δ) • F₀ + ((1 / (2 * lam')) • χ₁ - (1 / (2 * lam')) • χ₂)) :
    IsThm42Form σ f g h := by
  have h2mρ : 2 - ρ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at hparam; exact hparam)
  have hE_even : starMap σ (F₀ + (4 * α) • (G₀ + (1 / 2 * δ ^ 2) • F₀)) =
      F₀ + (4 * α) • (G₀ + (1 / 2 * δ ^ 2) • F₀) := funext fun x ↦ by
    have sF : F₀ (σ x) = F₀ x := congrFun hsF₀ x; have sG : G₀ (σ x) = G₀ x := congrFun hsG₀ x
    simp [sF, sG]
  have hnot_all_even : starMap σ χ₁ = χ₁ → starMap σ χ₂ = χ₂ → starMap σ χ₃ = χ₃ → False := by
    intro hs1 hs2 hs3; apply hH₀_ne; ext x
    have h1 := congrFun hsH₀ x; have h2 := congrFun hH₀ x; rw [hH₀, hF₀] at h1; rw [hF₀] at h2
    have s1 : χ₁ (σ x) = χ₁ x := congrFun hs1 x; have s2 : χ₂ (σ x) = χ₂ x := congrFun hs2 x
    have s3 : χ₃ (σ x) = χ₃ x := congrFun hs3 x
    simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.neg_apply, Pi.zero_apply, s1, s2, s3] at h1 h2 ⊢; linear_combination h1 / 2 + h2
  have hperm12 : starMap σ χ₁ = χ₂ → starMap σ χ₂ = χ₁ → starMap σ χ₃ = χ₃ →
      α * ρ = α * (2 - ρ) → IsThm42Form σ f g h := fun hs1 hs2 hs3 ha12 ↦ by
    have hρ1 : ρ = 1 := by
      have hsub := (mul_eq_zero.mp (show α * (2 * ρ - 2) = 0 by
        linear_combination ha12)).resolve_left hα; linear_combination hsub / 2
    have hδ0 : δ = 0 := by
      have hc0 := eq_zero_of_smul_sub_eq_zero h12 (c := 4 * α * (δ / lam')) (funext fun x ↦ by
        have h1 := congrFun hE_even x; have hF1 := congrFun hF₀ x; have hG1 := congrFun hG₀ x
        have hFs := congrFun hF₀ (σ x); have hGs := congrFun hG₀ (σ x); rw [hρ1] at hF1 hG1 hFs hGs
        have s1 : χ₁ (σ x) = χ₂ x := congrFun hs1 x; have s2 : χ₂ (σ x) = χ₁ x := congrFun hs2 x
        have s3 : χ₃ (σ x) = χ₃ x := congrFun hs3 x
        simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, s1, s2, s3] at h1 hF1 hG1 hFs hGs ⊢
        field_simp [hlam'] at h1 hG1 hGs ⊢; apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
        linear_combination -lam' * h1 - (2 * lam') * (hF1 - hFs) - α * (hG1 - hGs))
      by_contra hδ_ne; exact div_ne_zero hδ_ne hlam'
        ((mul_eq_zero.mp hc0).resolve_left (mul_ne_zero (by norm_num) hα))
    have hp1 : 2 * α * lam' ^ 2 = 1 := by rw [hρ1] at hparam; linear_combination hparam
    have h2l : 2 * lam' ≠ 0 := mul_ne_zero two_ne_zero hlam'; let c : ℂ := -Complex.I / (2 * lam')
    have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h2l
    have hc2 : c ^ 2 = -(α / 2) := by
      dsimp only [c]; field_simp [h2l]; rw [Complex.I_sq]; linear_combination hp1
    apply thm_4_2_branchE_of_FGH hχ₃ hχ₁ hs3 h13.symm (by rw [hs1]; exact h12.symm) hc0
      hf_eq hg_eq hh_eq
    · ext x; rw [hF₀, hρ1, ← hs1]; simp [hc2]; ring
    · ext x; rw [hG₀, hδ0, hρ1, ← hs1]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply]; ring
    · ext x; rw [hH₀, hδ0, ← hs1]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply, c]
      field_simp [h2l]; rw [Complex.I_sq]; ring
  have hperm_swap : ∀ {ψ₁ ψ₂ : S → ℂ} {ρ' lam'' : ℂ},
      IsSemigroupMultiplicative ψ₁ → IsSemigroupMultiplicative ψ₂ →
      ψ₁ ≠ ψ₂ → ψ₁ ≠ χ₃ → ψ₂ ≠ χ₃ → lam'' ≠ 0 → 2 * α * lam'' ^ 2 * ρ' * (2 - ρ') = 1 →
      F₀ = (α * ρ') • ψ₁ + (α * (2 - ρ')) • ψ₂ - (2 * α) • χ₃ →
      G₀ = (-(1 / 2 * δ ^ 2)) • F₀ + ((1 / 4 * ρ') • ψ₁ + (1 / 4 * (2 - ρ')) • ψ₂ +
        (1 / 2 : ℂ) • χ₃) + δ • ((1 / (2 * lam'')) • ψ₁ - (1 / (2 * lam'')) • ψ₂) →
      H₀ = (-δ) • F₀ + ((1 / (2 * lam'')) • ψ₁ - (1 / (2 * lam'')) • ψ₂) →
      starMap σ ψ₁ = χ₃ → starMap σ χ₃ = ψ₁ → starMap σ ψ₂ = ψ₂ →
      α * ρ' = -2 * α → IsThm42Form σ f g h := by
    intro ψ₁ ψ₂ ρ' lam'' hψ₁ hψ₂ hp12 hp13 hp23 hlam'' hparam' hF' hG' hH' hs1 hs3 hs2 ha13
    have hρm2 : ρ' = -2 := by
      have hsub := (mul_eq_zero.mp (show α * (ρ' + 2) = 0 by
        linear_combination ha13)).resolve_left hα; linear_combination hsub
    have hδ2l : δ = 2 * lam'' := by
      have hc0 := eq_zero_of_smul_sub_eq_zero hp13 (c := 2 * α * (2 * lam'' - δ)) (funext fun x ↦ by
        have h1 := congrFun hE_even x; have hF1 := congrFun hF' x; have hG1 := congrFun hG' x
        have hFs := congrFun hF' (σ x); have hGs := congrFun hG' (σ x)
        rw [hρm2] at hF1 hG1 hFs hGs
        have s1 : ψ₁ (σ x) = χ₃ x := congrFun hs1 x; have s3 : χ₃ (σ x) = ψ₁ x := congrFun hs3 x
        have s2 : ψ₂ (σ x) = ψ₂ x := congrFun hs2 x
        simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, s1, s3, s2] at h1 hF1 hG1 hFs hGs ⊢
        field_simp [mul_ne_zero two_ne_zero hlam''] at h1 hG1 hGs
        apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
        linear_combination lam'' * h1 + (2 * lam'') * (hF1 - hFs) + α * (hG1 - hGs))
      have hsub := (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero two_ne_zero hα)
      linear_combination -hsub
    have hp1 : 16 * α * lam'' ^ 2 = -1 := by
      have h1 := hparam'; rw [hρm2] at h1; linear_combination -h1
    let c : ℂ := Complex.I * 4 * lam'' * α; have hc0 : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num)) hlam'') hα
    have hc2 : c ^ 2 = α := by
      have hI2 := Complex.I_sq; dsimp only [c]
      linear_combination (16 * lam'' ^ 2 * α ^ 2) * hI2 - α * hp1
    apply thm_4_2_branchE_of_FGH hψ₂ hψ₁ hs2 hp12.symm (by rw [hs1]; exact hp13.symm) hc0
      hf_eq hg_eq hh_eq
    · ext x; rw [hF', hρm2, ← hs1]; simp [hc2]; ring
    · ext x; rw [hG', hF', hδ2l, hρm2, ← hs1]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply]
      field_simp [mul_ne_zero two_ne_zero hlam'']
      linear_combination (2 : ℂ) * (ψ₁ x + ψ₁ (σ x) - 2 * ψ₂ x) * hp1
    · ext x; rw [hH', hF', hδ2l, hρm2, ← hs1]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply, c]
      field_simp [mul_ne_zero two_ne_zero hlam'']
      rw [Complex.I_sq]; linear_combination (ψ₁ x - ψ₂ x) * hp1
  have h_F0_cases :
      (starMap σ χ₁ = χ₂ ∧ starMap σ χ₂ = χ₁ ∧ starMap σ χ₃ = χ₃ ∧ α * ρ = α * (2 - ρ)) ∨
      (starMap σ χ₁ = χ₃ ∧ starMap σ χ₃ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ α * ρ = -2 * α) ∨
      (starMap σ χ₂ = χ₃ ∧ starMap σ χ₃ = χ₂ ∧ starMap σ χ₁ = χ₁ ∧ α * (2 - ρ) = -2 * α) := by
    have h_two : ∀ {ψ₁ ψ₂ : S → ℂ} {b₁ b₂ : ℂ}, IsSemigroupMultiplicative ψ₁ →
        IsSemigroupMultiplicative ψ₂ → ψ₁ ≠ 0 → ψ₂ ≠ 0 → ψ₁ ≠ ψ₂ → b₁ ≠ 0 → b₂ ≠ 0 →
        F₀ = b₁ • ψ₁ + b₂ • ψ₂ → (starMap σ ψ₁ = ψ₁ ∧ starMap σ ψ₂ = ψ₂) ∨
          (starMap σ ψ₁ = ψ₂ ∧ starMap σ ψ₂ = ψ₁ ∧ b₁ = b₂) :=
      fun hψ₁ hψ₂ h10 h20 h12' hb1 hb2 hFe ↦
        even_sum_two_multiplicative hσ hψ₁ hψ₂ h10 h20 h12' hb1 hb2 (by rwa [← hFe])
    have hm2α : -(2 * α) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hα)
    by_cases hχ1_0 : χ₁ = 0
    · subst hχ1_0; rcases h_two hχ₂ hχ₃ h12.symm h13.symm h23 (mul_ne_zero hα h2mρ) hm2α
        (by ext x; rw [hF₀]; simp; ring) with ⟨hs2, hs3⟩ | ⟨hs2, hs3, ha⟩
      · exact False.elim (hnot_all_even rfl hs2 hs3)
      · exact Or.inr (Or.inr ⟨hs2, hs3, rfl, by linear_combination ha⟩)
    · by_cases hχ2_0 : χ₂ = 0
      · subst hχ2_0; rcases h_two hχ₁ hχ₃ hχ1_0 h23.symm h13 (mul_ne_zero hα hρ) hm2α
          (by ext x; rw [hF₀]; simp; ring) with ⟨hs1, hs3⟩ | ⟨hs1, hs3, ha⟩
        · exact False.elim (hnot_all_even hs1 rfl hs3)
        · exact Or.inr (Or.inl ⟨hs1, hs3, rfl, by linear_combination ha⟩)
      · by_cases hχ3_0 : χ₃ = 0
        · subst hχ3_0; rcases h_two hχ₁ hχ₂ hχ1_0 hχ2_0 h12 (mul_ne_zero hα hρ)
            (mul_ne_zero hα h2mρ) (by ext x; rw [hF₀]; simp) with ⟨hs1, hs2⟩ | ⟨hs1, hs2, ha⟩
          · exact False.elim (hnot_all_even hs1 hs2 rfl)
          · exact Or.inl ⟨hs1, hs2, rfl, ha⟩
        · rcases even_sum_three_multiplicative (a₃ := -(2 * α)) hσ hχ₁ hχ₂ hχ₃ hχ1_0 hχ2_0 hχ3_0
            h12 h13 h23 (mul_ne_zero hα hρ) (mul_ne_zero hα h2mρ) hm2α (funext fun x ↦ by
              have hx := congrFun hsF₀ x; rw [hF₀] at hx
              simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul] at hx ⊢; linear_combination hx) with
            ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3, ha⟩ | ⟨hs1, hs3, hs2, ha⟩ | ⟨hs2, hs3, hs1, ha⟩
          · exact False.elim (hnot_all_even hs1 hs2 hs3)
          · exact Or.inl ⟨hs1, hs2, hs3, ha⟩
          · exact Or.inr (Or.inl ⟨hs1, hs3, hs2, by linear_combination ha⟩)
          · exact Or.inr (Or.inr ⟨hs2, hs3, hs1, by linear_combination ha⟩)
  rcases h_F0_cases with ⟨hs1, hs2, hs3, ha⟩ | ⟨hs1, hs3, hs2, ha⟩ | ⟨hs2, hs3, hs1, ha⟩
  · exact hperm12 hs1 hs2 hs3 ha
  · exact hperm_swap hχ₁ hχ₂ h12 h13 h23 hlam' hparam hF₀ hG₀ hH₀ hs1 hs3 hs2 ha
  · exact hperm_swap hχ₂ hχ₁ h12.symm h23 h13 (neg_ne_zero.mpr hlam')
      (by linear_combination hparam) (by ext x; rw [hF₀]; simp; ring)
      (by ext x; rw [hG₀]; simp; field_simp [mul_ne_zero two_ne_zero hlam']; ring)
      (by ext x; rw [hH₀]; simp; field_simp [mul_ne_zero two_ne_zero hlam']; ring)
      hs2 hs3 hs1 ha
private theorem thm_4_2_caseA2 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} {lam : ℂ}
    (hhe : evenPart σ h = lam • evenPart σ f) (hfo0 : oddPart σ f = 0)
    (hho_ne : oddPart σ h ≠ 0) (hgo_eq : oddPart σ g = (-lam) • oddPart σ h)
    (heq_minus11 : ∀ x y : S, evenPart σ f (x * y) =
      evenPart σ f x * (evenPart σ g y + (lam ^ 2 / 2) * evenPart σ f y) +
      evenPart σ f y * (evenPart σ g x + (lam ^ 2 / 2) * evenPart σ f x) -
      oddPart σ h x * oddPart σ h y) : IsThm42Form σ f g h := by
  let F₀ : S → ℂ := evenPart σ f; let G₀ : S → ℂ := evenPart σ g + (lam ^ 2 / 2) • evenPart σ f
  let H₀ : S → ℂ := Complex.I • oddPart σ h
  have hsF₀ : starMap σ F₀ = F₀ := funext (isInvolutionEven_evenPart hσ f)
  have hsG₀ : starMap σ G₀ = G₀ := funext fun x ↦ by
    dsimp only [G₀, starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [isInvolutionEven_evenPart hσ g x, isInvolutionEven_evenPart hσ f x]
  have hsH₀ : starMap σ H₀ = -H₀ := funext fun x ↦ by
    dsimp only [H₀, starMap_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [isInvolutionOdd_oddPart hσ h x, mul_neg]
  have hH₀_ne : H₀ ≠ 0 :=
    fun h0 ↦ hho_ne (funext fun x ↦ (mul_eq_zero.mp (congrFun h0 x)).resolve_left Complex.I_ne_zero)
  have hf_eq : f = F₀ := eq_evenPart_of_oddPart_eq_zero σ hfo0
  have hg_eq : g = (-(lam ^ 2 / 2)) • F₀ + G₀ + (Complex.I * lam) • H₀ := funext fun x ↦ by
    have hd := evenPart_add_oddPart σ g x; have hgox := congrFun hgo_eq x
    dsimp only [F₀, G₀, H₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd hgox ⊢
    have hI2 := Complex.I_sq; linear_combination -hd + hgox - lam * oddPart σ h x * hI2
  have hh_eq : h = lam • F₀ - Complex.I • H₀ := funext fun x ↦ by
    have hd := evenPart_add_oddPart σ h x; have hhex := congrFun hhe x
    dsimp only [F₀, H₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd hhex ⊢
    have hI2 := Complex.I_sq; linear_combination -hd + hhex + oddPart σ h x * hI2
  have hcs : IsCosineSineAddition F₀ G₀ H₀ := fun x y ↦ by
    have h1 := heq_minus11 x y; dsimp only [F₀, G₀, H₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hI2 := Complex.I_sq; linear_combination h1 - oddPart σ h x * oddPart σ h y * hI2
  have hli : LinearIndependent ℂ ![F₀, H₀] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hev : c 0 • F₀ = 0 := by
      have h1 := congrArg (evenPart σ) hc
      rwa [evenPart_add, evenPart_smul, evenPart_smul, evenPart_of_starMap_eq hsF₀,
        evenPart_of_starMap_neg hsH₀, smul_zero, add_zero, evenPart_zero] at h1
    have hodd : c 1 • H₀ = 0 := funext fun x ↦ by
      have hx := congrFun hc x; have h0x := congrFun hev x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx h0x ⊢
      linear_combination hx - h0x
    obtain ⟨x₁, hx₁⟩ := exists_apply_ne_zero hH₀_ne; obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, F₀ x₀ ≠ 0 := by
      by_contra! h0; apply hH₀_ne; ext x; have h1 := hcs x x
      rw [h0 (x * x), h0 x, zero_mul, mul_zero, zero_add, zero_add] at h1
      exact mul_self_eq_zero.mp h1.symm
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (congrFun hev x₀)).resolve_right hx₀
    · exact (mul_eq_zero.mp (congrFun hodd x₁)).resolve_right hx₁
  obtain ⟨δ, F₁, G₁, H₁, h14, hF1, hG1, hH1⟩ : ∃ (δ : ℂ) (F₁ G₁ H₁ : S → ℂ),
      IsOrdinaryCosineSineForm14 F₁ G₁ H₁ ∧ F₀ = F₁ ∧
      G₀ = (-(1 / 2 * δ ^ 2)) • F₁ + G₁ + δ • H₁ ∧ H₀ = (-δ) • F₁ + H₁ := by
    rcases thm_ordinary_cosine_sine hcs hli with h14 | hex
    · exact ⟨0, F₀, G₀, H₀, h14, rfl, by ext x; simp, by ext x; simp⟩
    · exact hex
  subst hF1; have h_branchD_zero : ∀ {μ : S → ℂ} {k₀ : ℂ}, IsSemigroupMultiplicative μ →
      G₀ = 0 → H₀ = k₀ • μ → starMap σ μ = -μ → IsThm42Form σ f g h :=
    fun {μ k₀} hμ hG₀_0 hH₀_eq hμs_odd ↦ by
      have hμ_sq0 := eq_zero_on_mul_of_starMap_neg hμ hμs_odd
      have hH₀_sq0 : ∀ x y : S, H₀ x * H₀ y = 0 := fun x y ↦ by
        rw [hH₀_eq]; simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, hμ_sq0 x y, mul_zero]
      have hH₀_add : IsChiAdditive (0 : S → ℂ) H₀ :=
        ⟨fun _ _ ↦ by simp, fun x y ↦ by rw [hH₀_eq]; simp [hμ x y, hμ_sq0 x y]⟩
      right; right; right; left; refine ⟨F₀, 0, H₀, lam, fun _ _ ↦ by simp, hH₀_add, hH₀_ne,
        ⟨hH₀_add, fun x y ↦ by have h1 := hcs x y; rw [hG₀_0] at h1; simpa [hH₀_sq0 x y] using h1⟩,
        hsF₀, rfl, hsH₀, hf_eq, by rw [hg_eq, hG₀_0], hh_eq⟩
  have h_lin_contra : ∀ {μ χ : S → ℂ}, IsSemigroupMultiplicative μ → IsSemigroupMultiplicative χ →
      μ ≠ 0 → χ ≠ 0 → χ ≠ μ → starMap σ χ = χ →
      (1 : ℂ) • starMap σ μ + (1 : ℂ) • μ + (-2 : ℂ) • χ = 0 → False :=
    fun {μ χ} hμ hχ hμ0 hχ0 hχμ hχs hlin ↦ by
      have hsμ_ne : starMap σ μ ≠ 0 :=
        fun h0 ↦ hμ0 (starMap_injective hσ (h0.trans (starMap_zero σ).symm))
      by_cases hμs : starMap σ μ = μ
      · exact two_ne_zero (eq_zero_of_isSemigroupMultiplicative_pair (a := 2) (b := -2) hμ hχ
          hμ0 hχ0 hχμ.symm (by ext y; have hy := congrFun hlin y; rw [hμs] at hy
                               simpa [two_mul] using hy)).1
      · exact one_ne_zero (eq_zero_of_isSemigroupMultiplicative_triple
          (IsSemigroupMultiplicative.starMap hμ) hμ hχ hsμ_ne hμ0 hχ0 hμs
          (fun h0 ↦ hχμ (starMap_injective hσ (by rw [h0, hχs]))) hχμ.symm hlin).1
  rcases h14 with ⟨χ, φ, hχ, hφ, hφ_ne, htype, hG1_eq, hH1_eq⟩ |
    ⟨χ, μ, φ, c, hχ, hμ, hχμ, hφ, hφ_ne, hc0, hF1_eq, hG1_eq, hH1_eq⟩ |
    ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hφ, hφ_ne, ha0, hb0, hab, hF1_eq, hG1_eq, hH1_eq⟩ |
    ⟨χ₁, χ₂, χ₃, α, lam', ρ, hχ₁, hχ₂, hχ₃, h12, h13, h23, hα, hlam', hρ, hparam,
      hF1_eq, hG1_eq, hH1_eq⟩
  · rw [hG1_eq] at hG1; rw [hH1_eq] at hH1
    have hsφ : ∀ x : S, φ (σ x) = 2 * δ * F₀ x - φ x := fun x ↦ by
      have h1 := congrFun hsH₀ x; have hFx : F₀ (σ x) = F₀ x := congrFun hsF₀ x; rw [hH1] at h1
      simp only [starMap_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hFx] at h1
      linear_combination h1
    have hsχ : ∀ x : S, χ (σ x) = χ x + 2 * δ * φ x - 2 * δ ^ 2 * F₀ x := fun x ↦ by
      have h1 := congrFun hsG₀ x; have hFx : F₀ (σ x) = F₀ x := congrFun hsF₀ x
      rw [hG1, hH1_eq] at h1
      simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsφ x, hFx] at h1
      linear_combination h1
    have hδ0 : δ = 0 := by
      by_contra hδ_ne
      have hrel : ∀ x y : S, 3 * H₀ x * H₀ y + δ ^ 2 * F₀ x * F₀ y = 0 := fun x y ↦ by
        have h1 := hsφ (x * y); rw [hφ.apply_mul x y, htype.2 x y] at h1
        have h2 : φ (σ (x * y)) = φ (σ x) * χ (σ y) + χ (σ x) * φ (σ y) :=
          (congrArg φ (map_mul σ x y)).trans (hφ.apply_mul (σ x) (σ y))
        rw [hsφ x, hsφ y, hsχ x, hsχ y] at h2
        have hH1x := congrFun hH1 x; have hH1y := congrFun hH1 y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hH1x hH1y
        exact (mul_eq_zero.mp (show (2 * δ) * (3 * H₀ x * H₀ y + δ ^ 2 * F₀ x * F₀ y) = 0 by
          linear_combination h2 - h1 + 6 * δ * H₀ y * hH1x +
            6 * δ * (-δ * F₀ x + φ x) * hH1y)).resolve_left (mul_ne_zero (by norm_num) hδ_ne)
      obtain ⟨z₁, z₂, hdet⟩ := exists_det_ne_zero_of_linearIndependent_pair hli
      apply hdet; have r11 := hrel z₁ z₁; have r12 := hrel z₁ z₂
      have hsq0 := (mul_eq_zero.mp (show (-3 * δ ^ 2) * (F₀ z₁ * H₀ z₂ - F₀ z₂ * H₀ z₁) ^ 2 = 0 by
        linear_combination (3 * H₀ z₁ * H₀ z₂ + δ ^ 2 * F₀ z₁ * F₀ z₂) * r12 -
          (3 * H₀ z₂ * H₀ z₂ + δ ^ 2 * F₀ z₂ * F₀ z₂) * r11)).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ_ne))
      exact mul_self_eq_zero.mp (by rwa [sq] at hsq0)
    right; right; right; left; have hG0χ : G₀ = χ := by rw [hG1, hδ0]; ext x; simp
    have hH0φ : H₀ = φ := by rw [hH1, hδ0]; ext x; simp
    exact ⟨F₀, χ, φ, lam, hχ, hφ, hφ_ne, htype, hsF₀, by ext x; simp [hsχ x, hδ0],
      by ext x; simp [hsφ x, hδ0], hf_eq, by rw [hg_eq, hG0χ, hH0φ], by rw [hh_eq, hH0φ]⟩
  · rw [hG1_eq] at hG1; rw [hH1_eq] at hH1
    have h1_H : ∀ x : S,
        -δ * F₀ x + (c * μ (σ x) - c * χ (σ x)) = δ * F₀ x - (c * μ x - c * χ x) := fun x ↦ by
      have h1 := congrFun hsH₀ x; have hFx : F₀ (σ x) = F₀ x := congrFun hsF₀ x; rw [hH1] at h1
      simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, hFx] at h1; linear_combination h1
    have h1_G : ∀ x : S,
        χ (σ x) + δ * (c * μ (σ x) - c * χ (σ x)) = χ x + δ * (c * μ x - c * χ x) := fun x ↦ by
      have h1 := congrFun hsG₀ x; have hFx : F₀ (σ x) = F₀ x := congrFun hsF₀ x
      rw [hG1, hH1_eq] at h1
      simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hFx] at h1
      linear_combination h1
    by_cases hχ0 : χ = 0
    · subst hχ0; have hδ0 : δ = 0 := by
        by_contra hδ_ne
        have hμ_ev : starMap σ μ = μ := starMap_eq_of_smul_sub_eq_zero (c := δ * c)
          (mul_ne_zero hδ_ne hc0) fun x ↦ by
            have hG := h1_G x; simp only [Pi.zero_apply] at hG; linear_combination hG
        apply hH₀_ne; ext x; have hH := h1_H x; have hHx := congrFun hH1 x
        have hμx : μ (σ x) = μ x := congrFun hμ_ev x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, hμx] at hH hHx ⊢
        exact (mul_eq_zero.mp (show 2 * H₀ x = 0 by linear_combination 2 * hHx + hH)).resolve_left
          two_ne_zero
      refine h_branchD_zero (k₀ := c) hμ (by rw [hG1, hδ0]; ext x; simp)
        (by rw [hH1, hδ0]; ext x; simp) (starMap_eq_neg_of_smul_add_eq_zero (c := c) hc0 fun x ↦ by
          have hx := h1_H x; simp only [hδ0, neg_zero, zero_mul, zero_add, Pi.zero_apply] at hx
          linear_combination hx)
    · exfalso; have hχ_ne : χ ≠ 0 := hχ0
      have hδ0 : δ = 0 := by
        have hzero : (2 * δ ^ 2 * c) • φ = 0 := prop_3_1
          ⟨hχ, fun x y ↦ by simp [hφ.apply_mul x y]; ring⟩ (Finset.univ : Finset (Fin 3))
          ![1, 2 * δ ^ 2 * c ^ 2 - 2 * δ * c, -1 - 2 * δ ^ 2 * c ^ 2 + 2 * δ * c]
          ![starMap σ χ, μ, χ] (fun i _ ↦ by
            fin_cases i <;> first | exact IsSemigroupMultiplicative.starMap hχ | assumption)
          (fun x ↦ by
            have hH := h1_H x; have hG := h1_G x; have hFx := congrFun hF1_eq x
            simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
              Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hFx ⊢
            linear_combination δ * hH - hG + 2 * δ ^ 2 * hFx)
        obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hφ_ne
        exact mul_self_eq_zero.mp (by
          rw [← sq]; exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
            (congrFun hzero x₀)).resolve_right hx₀)).resolve_right hc0)).resolve_left two_ne_zero)
      have hχs : starMap σ χ = χ := funext fun x ↦ by
        have h1 := congrFun hsG₀ x; rw [hG1, hδ0] at h1; simpa using h1
      have hodd_comb : starMap σ (c • μ - c • χ) = -(c • μ - c • χ) :=
        funext fun x ↦ by simpa [hδ0] using h1_H x
      have hμ_ne : μ ≠ 0 := fun hμ0 ↦ by
        subst hμ0; exact hχ_ne (eq_zero_of_starMap_eq_and_neg hχs
          (starMap_eq_neg_of_smul_add_eq_zero hc0 fun x ↦ by
            have hx := congrFun hodd_comb x; simp at hx; linear_combination -hx))
      exact h_lin_contra hμ hχ hμ_ne hχ_ne hχμ hχs (funext fun x ↦ by
        have ho := congrFun hodd_comb x; have hχx : χ (σ x) = χ x := congrFun hχs x
        simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, Pi.zero_apply, one_mul, hχx] at ho ⊢
        exact (mul_eq_zero.mp (show c * (μ (σ x) + μ x + -2 * χ x) = 0 by
          linear_combination ho)).resolve_left hc0)
  · rw [hG1_eq] at hG1; rw [hH1_eq] at hH1
    have hE_ev : starMap σ ((2 * a * (b - δ)) • μ + (2 * a * δ) • χ) =
        (2 * a * (b - δ)) • μ + (2 * a * δ) • χ := funext fun x ↦ by
      have hF := congrFun hsF₀ x; have hG := congrFun hsG₀ x
      rw [hF1_eq] at hF; rw [hG1, hF1_eq, hH1_eq] at hG
      simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hF hG ⊢
      linear_combination (2 * a * b) * hG + (a * b * δ ^ 2 + 2 * δ - b) * hF
    have h_ev1 : ∀ {u v : S → ℂ} {c₁ c₂ : ℂ}, c₁ ≠ 0 → c₂ = 0 →
        starMap σ (c₁ • u + c₂ • v) = c₁ • u + c₂ • v → starMap σ u = u := fun hc₁ hc₂ hev ↦
      starMap_eq_of_smul_sub_eq_zero hc₁ fun x ↦ by
        have hx := congrFun hev x; rw [hc₂] at hx
        simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
          add_zero] at hx; rw [mul_sub, sub_eq_zero]; exact hx
    have h_even_contra : starMap σ μ = μ → starMap σ χ = χ → False := fun hsμ hsχ ↦ by
      have hsφ : starMap σ φ = φ := starMap_eq_of_smul_sub_eq_zero (c := -(a * b))
        (neg_ne_zero.mpr (mul_ne_zero ha0 hb0)) fun x ↦ by
        have h1 := congrFun hsF₀ x; rw [hF1_eq] at h1
        have hμx : μ (σ x) = μ x := congrFun hsμ x; have hχx : χ (σ x) = χ x := congrFun hsχ x
        simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hμx, hχx] at h1; linear_combination h1
      apply hH₀_ne; ext x; have h1 := congrFun hsH₀ x; have h2 := congrFun hH1 x
      rw [hH1, hF1_eq] at h1; rw [hF1_eq] at h2; have hμx : μ (σ x) = μ x := congrFun hsμ x
      have hχx : χ (σ x) = χ x := congrFun hsχ x; have hφx : φ (σ x) = φ x := congrFun hsφ x
      simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, Pi.zero_apply, hμx, hχx, hφx] at h1 h2 ⊢; linear_combination h1 / 2 + h2
    by_cases hχ0 : χ = 0
    · subst hχ0; by_cases hbd : b = δ
      · subst hbd; refine h_branchD_zero (k₀ := b * a) hμ ?_ ?_ ?_
        · ext x; have h1 := congrFun hG1 x; rw [hF1_eq, hH1_eq] at h1
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            mul_zero, add_zero] at h1 ⊢
          linear_combination h1 + ((1 / 2 : ℂ) * μ x + (b / 2) * φ x) * hab
        · ext x; have h1 := congrFun hH1 x; rw [hF1_eq] at h1
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            mul_zero, add_zero] at h1 ⊢; linear_combination h1 + φ x * hab
        · refine starMap_eq_neg_of_smul_add_eq_zero (c := b * a) (mul_ne_zero hb0 ha0) fun x ↦ ?_
          have hx := congrFun hsH₀ x; have h1 := congrFun hH1 x; have h1s := congrFun hH1 (σ x)
          rw [hF1_eq] at h1 h1s; simp only [starMap_apply, Pi.add_apply, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply, mul_zero,
            add_zero] at hx h1 h1s; linear_combination hx - h1s - h1 - (φ (σ x) + φ x) * hab
      · exact False.elim (h_even_contra (h_ev1 (u := μ) (v := 0) (c₁ := 2 * a * (b - δ)) (c₂ := 0)
          (mul_ne_zero (mul_ne_zero two_ne_zero ha0) (sub_ne_zero.mpr hbd)) rfl
          (by simpa using hE_ev)) rfl)
    · exfalso; have hχ_ne : χ ≠ 0 := hχ0
      by_cases hδ0 : δ = 0
      · have hμ_ev := h_ev1 (u := μ) (v := χ) (c₁ := 2 * a * (b - δ)) (c₂ := 2 * a * δ)
          (by rw [hδ0, sub_zero]; exact mul_ne_zero (mul_ne_zero two_ne_zero ha0) hb0)
          (by simp [hδ0]) hE_ev
        have hφ_comb : ∀ x : S, (2 * b) * φ x = χ x - χ (σ x) := fun x ↦ by
          have h1 := congrFun hsG₀ x; have h2 := congrFun hsH₀ x
          have hμx : μ (σ x) = μ x := congrFun hμ_ev x; rw [hG1, hδ0] at h1; rw [hH1, hδ0] at h2
          simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.neg_apply, neg_zero, zero_mul, zero_add, hμx] at h1 h2
          linear_combination 2 * h1 + b * h2
        exact not_isChiAdditive_smul_sub_multiplicative (k := 1 / (2 * b)) hφ hφ_ne hχ
          (IsSemigroupMultiplicative.starMap hχ)
          (fun (h0 : χ = starMap σ χ) ↦ hφ_ne (prop_3_1 hφ ({χ} : Finset (S → ℂ)) (fun _ ↦ 0)
            (fun ψ ↦ ψ) (fun ψ hψ ↦ by simp only [Finset.mem_singleton] at hψ; rwa [hψ])
            (fun x ↦ by
              have hx := hφ_comb x; have h0x : χ (σ x) = χ x := (congrFun h0 x).symm
              rw [h0x] at hx; simp only [Finset.sum_singleton, zero_mul]
              exact (mul_eq_zero.mp (show (2 * b) * φ x = 0 by linear_combination hx)).resolve_left
                (mul_ne_zero two_ne_zero hb0))))
          (funext fun x ↦ by
            have hx := hφ_comb x; simp; field_simp [hb0]; linear_combination hx)
      · have hbd : b ≠ δ := fun hbd ↦ by
          have hχs := h_ev1 (u := χ) (v := μ) (c₁ := 2 * a * δ) (c₂ := 2 * a * (b - δ))
            (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hδ0) (by rw [hbd, sub_self, mul_zero])
            (by simpa [add_comm] using hE_ev)
          by_cases hμ0 : μ = 0
          · subst hμ0; exact h_even_contra rfl hχs
          · have h3 : 1 + a * δ ^ 2 = 0 := by linear_combination hab - a * (b + δ) * hbd
            exact h_lin_contra hμ hχ hμ0 hχ_ne hχμ hχs (funext fun y ↦ by
              have h1y := congrFun hsH₀ y; have hχy : χ (σ y) = χ y := congrFun hχs y
              rw [hH1, hF1_eq, hbd] at h1y; simp only [starMap_apply, Pi.add_apply, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply, one_mul, hχy] at h1y ⊢
              linear_combination (mul_eq_zero.mp (show (δ * a) * (μ (σ y) + μ y + -2 * χ y) = 0 by
                linear_combination h1y - (φ (σ y) + φ y) * h3)).resolve_left
                (mul_ne_zero hδ0 ha0))
        by_cases hμ0 : μ = 0
        · subst hμ0; exact h_even_contra rfl (h_ev1 (u := χ) (v := 0) (c₁ := 2 * a * δ) (c₂ := 0)
            (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hδ0) rfl (by simpa [add_comm] using hE_ev))
        · rcases even_sum_two_multiplicative hσ hμ hχ hμ0 hχ_ne hχμ.symm
            (mul_ne_zero (mul_ne_zero two_ne_zero ha0) (sub_ne_zero.mpr hbd))
            (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hδ0) hE_ev with
            ⟨hsμ, hsχ⟩ | ⟨hsμ, hsχ, ha_eq⟩
          · exact h_even_contra hsμ hsχ
          · have hb2δ : b = 2 * δ := by
              have hsub := (mul_eq_zero.mp (show 2 * a * (b - 2 * δ) = 0 by
                linear_combination ha_eq)).resolve_left (mul_ne_zero two_ne_zero ha0)
              linear_combination hsub
            have hhalf : 1 + δ * a * b = 1 / 2 := by
              linear_combination (1 / 2 : ℂ) * hab - (1 / 2 : ℂ) * a * b * hb2δ
            have hsφ_odd : starMap σ φ = -φ := starMap_eq_neg_of_smul_add_eq_zero
              (c := 1 + δ * a * b) (by rw [hhalf]; norm_num) fun x ↦ by
                have h1 := congrFun hsH₀ x; have hμx : μ (σ x) = χ x := congrFun hsμ x
                have hχx : χ (σ x) = μ x := congrFun hsχ x; rw [hH1, hF1_eq] at h1
                simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.neg_apply, hμx, hχx] at h1; linear_combination h1
            exact not_isChiAdditive_smul_sub_multiplicative (k := -(1 / b)) hφ hφ_ne hμ hχ hχμ.symm
              (funext fun x ↦ by
                have sφ : φ (σ x) = -φ x := congrFun hsφ_odd x
                have hμx : μ (σ x) = χ x := congrFun hsμ x
                have hχx : χ (σ x) = μ x := congrFun hsχ x
                have h1 := congrFun hsF₀ x; rw [hF1_eq] at h1
                simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  hμx, hχx, sφ] at h1 ⊢; field_simp [hb0]
                have hsub := (mul_eq_zero.mp (show a * (2 * (μ x - χ x) + 2 * b * φ x) = 0 by
                  linear_combination h1)).resolve_left ha0; linear_combination hsub / 2)
  · rw [hG1_eq, hH1_eq] at hG1; rw [hH1_eq] at hH1
    exact thm_4_2_caseA2_case4 hσ hsF₀ hsG₀ hsH₀ hH₀_ne hf_eq hg_eq hh_eq
      hχ₁ hχ₂ hχ₃ h12 h13 h23 hα hlam' hρ hparam hF1_eq hG1 hH1
private theorem thm_4_2_caseA {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (hfe_sq : ¬EqOnMulSquare (evenPart σ f))
    {lam : ℂ} (hhe : evenPart σ h = lam • evenPart σ f) (hfo0 : oddPart σ f = 0)
    (hgo_eq : oddPart σ g = (-lam) • oddPart σ h)
    (heq_minus11 : ∀ x y : S, evenPart σ f (x * y) =
      evenPart σ f x * (evenPart σ g y + (lam ^ 2 / 2) * evenPart σ f y) +
      evenPart σ f y * (evenPart σ g x + (lam ^ 2 / 2) * evenPart σ f x) -
      oddPart σ h x * oddPart σ h y) : IsThm42Form σ f g h := by
  by_cases hho0 : oddPart σ h = 0
  · have hgo0 : oddPart σ g = 0 := by rw [hgo_eq, hho0, smul_zero]
    have hf_eq := eq_evenPart_of_oddPart_eq_zero σ hfo0
    have hg_eq := eq_evenPart_of_oddPart_eq_zero σ hgo0
    have hh_eq : h = lam • f := by rw [eq_evenPart_of_oddPart_eq_zero σ hho0, hhe, ← hf_eq]
    have hsine : IsSineAddition f (g + (lam ^ 2 / 2) • f) := fun x y ↦ by
      have h1 := heq_minus11 x y; rw [← hf_eq, ← hg_eq, hho0] at h1; simp at h1 ⊢
      linear_combination h1
    have hf_ne : f ≠ 0 := fun h0 ↦ hfe_sq fun x y ↦ by rw [← hf_eq, h0]; rfl
    obtain ⟨c, χ₁, χ₂, hχ₁, hχ₂, hsum12, hdiff12⟩ := hsine.exists_isSemigroupMultiplicative hf_ne
    have hsf : ∀ x : S, f (σ x) = f x := fun x ↦ hf_eq ▸ isInvolutionEven_evenPart hσ f x
    have hsg : ∀ x : S, g (σ x) = g x := fun x ↦ hg_eq ▸ isInvolutionEven_evenPart hσ g x
    have hs1 : starMap σ χ₁ = χ₁ := funext fun x ↦ by
      have h1 := hsum12 x; have h2 := hsum12 (σ x); have h3 := hdiff12 x; have h4 := hdiff12 (σ x)
      simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsf x, hsg x]
        at h1 h2 h3 h4 ⊢; linear_combination h1 - h2 + (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h4
    have hs2 : starMap σ χ₂ = χ₂ := funext fun x ↦ by
      have h1 := hsum12 x; have h2 := hsum12 (σ x); have h3 := hdiff12 x; have h4 := hdiff12 (σ x)
      simp only [starMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsf x, hsg x]
        at h1 h2 h3 h4 ⊢; linear_combination h1 - h2 - (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h4
    by_cases h12 : χ₁ = χ₂
    · subst h12; right; right; left
      have hg_χ : g = χ₁ - (lam ^ 2 / 2) • f :=
        funext fun x ↦ by have hx := hsum12 x; simp at hx ⊢; linear_combination hx
      have hφ_add : IsChiAdditive χ₁ f := ⟨hχ₁, fun x y ↦ by
        have h1 := hsine x y; rw [hg_χ] at h1; simp at h1 ⊢; linear_combination h1⟩
      have hχ_ne : χ₁ ≠ 0 := fun hχ0 ↦ hfe_sq fun x y ↦ by
        rw [← hf_eq]; have h1 := hφ_add.apply_mul x y; rw [hχ0] at h1; simpa using h1
      exact ⟨χ₁, f, lam, hχ₁, hχ_ne, hs1, hφ_add, hf_ne, funext hsf, rfl, hg_χ, hh_eq⟩
    · right; left
      have hc0 : c ≠ 0 := fun hc ↦ h12 (funext fun x ↦ by
        have hx := hdiff12 x; simp [hc] at hx; exact sub_eq_zero.mp hx.symm)
      have hf_form : f = (1 / (2 * c)) • (χ₁ - χ₂) := funext fun x ↦ by
        have hx := hdiff12 x; simp; field_simp [mul_ne_zero two_ne_zero hc0]; linear_combination hx
      have hg_form : g = ((2 * c - lam ^ 2) / (4 * c)) • χ₁ +
          ((2 * c + lam ^ 2) / (4 * c)) • χ₂ := funext fun x ↦ by
        have hx := hsum12 x; have hf_x := congrFun hf_form x; simp at hx hf_x ⊢
        field_simp [mul_ne_zero two_ne_zero hc0, mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hc0]
          at hf_x ⊢; linear_combination 4 * c * hx - (lam ^ 2) * hf_x
      exact ⟨χ₁, χ₂, lam, c, hχ₁, hχ₂, h12, hs1, hs2, hc0, hf_form, hg_form,
        funext fun x ↦ by rw [hh_eq, hf_form]; simp; ring⟩
  · exact thm_4_2_caseA2 hσ hhe hfo0 hho0 hgo_eq heq_minus11
private theorem thm_4_2_caseB1 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (hfe_sq : ¬EqOnMulSquare (evenPart σ f))
    {lam mu : ℂ} (hhe : evenPart σ h = lam • evenPart σ f)
    (heq000 : oddPart σ g + lam • oddPart σ h = mu • oddPart σ f)
    (hge_eq : evenPart σ g = (-mu) • evenPart σ f) (hfo_sq : EqOnMulSquare (oddPart σ f))
    (hD0 : lam ^ 2 - 2 * mu = 0)
    (heq42 : ∀ x y : S, evenPart σ f (x * y) =
      (lam ^ 2 - 2 * mu) * (evenPart σ f x * evenPart σ f y + oddPart σ f x * oddPart σ f y) -
      (lam * oddPart σ f x - oddPart σ h x) * (lam * oddPart σ f y - oddPart σ h y)) :
    IsThm42Form σ f g h := by
  let ψ : S → ℂ := evenPart σ f; let k : S → ℂ := oddPart σ f
  let φ : S → ℂ := Complex.I • (lam • k - oddPart σ h)
  have hψ_mul : ∀ x y : S, ψ (x * y) = φ x * φ y := fun x y ↦ by
    have h1 := heq42 x y; rw [hD0, zero_mul, zero_sub] at h1
    dsimp only [ψ, φ, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; have hI2 := Complex.I_sq
    linear_combination h1 -
      (lam * oddPart σ f x - oddPart σ h x) * (lam * oddPart σ f y - oddPart σ h y) * hI2
  have hφ_ne : φ ≠ 0 :=
    fun hφ0 ↦ hfe_sq fun x y ↦ by change ψ (x * y) = 0; rw [hψ_mul x y, hφ0]; simp
  obtain ⟨z₀, hz₀⟩ := exists_apply_ne_zero hφ_ne
  have hφ_mul_const : ∀ x y : S, φ (x * y) = (φ (z₀ * z₀) / (φ z₀ * φ z₀)) * φ x * φ y :=
    fun x y ↦ by
      have h1 : φ (x * y) * φ z₀ = φ x * φ (y * z₀) := by
        rw [← hψ_mul (x * y) z₀, mul_assoc, hψ_mul x (y * z₀)]
      have h2 : φ (y * z₀) * φ z₀ = φ y * φ (z₀ * z₀) := by
        rw [← hψ_mul (y * z₀) z₀, mul_assoc, hψ_mul y (z₀ * z₀)]
      field_simp [mul_ne_zero hz₀ hz₀]; linear_combination φ z₀ * h1 + φ x * h2
  have hsφ_pt : ∀ u : S, φ (σ u) = -φ u := fun u ↦ by
    dsimp only [φ, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [isInvolutionOdd_oddPart hσ f u, isInvolutionOdd_oddPart hσ h u]; ring
  have hφ_add : IsChiAdditive (0 : S → ℂ) φ :=
    (isChiAdditive_zero_iff_eq_zero_on_mul φ).mpr fun x y ↦ by
      have h1 := hsφ_pt (x * y)
      rw [map_mul, hφ_mul_const (σ x) (σ y), hφ_mul_const x y, hsφ_pt x, hsφ_pt y] at h1
      exact (mul_eq_zero.mp (show (2 : ℂ) * φ (x * y) = 0 by
        rw [hφ_mul_const x y]; linear_combination h1)).resolve_left two_ne_zero
  have hmu : mu = lam ^ 2 / 2 := by linear_combination -hD0 / 2
  right; right; right; right; right
  refine ⟨ψ, φ, k, lam, hφ_add, hφ_ne, ⟨hφ_add, fun x y ↦ by simp [hψ_mul x y]⟩,
    funext (isInvolutionEven_evenPart hσ f), funext hsφ_pt, isInvolutionOdd_oddPart hσ f,
    (isChiAdditive_zero_iff_eq_zero_on_mul k).mpr hfo_sq, (evenPart_add_oddPart_fun σ f).symm,
    ?_, ?_⟩
  · ext x; have hd := evenPart_add_oddPart σ g x; have hge_x := congrFun hge_eq x
    have heq0_x := congrFun heq000 x; simp only [ψ, φ, k, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hd hge_x heq0_x ⊢
    rw [hmu] at hge_x heq0_x; ring_nf; rw [Complex.I_sq]; linear_combination -hd + hge_x + heq0_x
  · ext x; have hd := evenPart_add_oddPart σ h x; have hhe_x := congrFun hhe x
    simp only [ψ, φ, k, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd hhe_x ⊢
    ring_nf; rw [Complex.I_sq]; linear_combination -hd + hhe_x
private theorem exists_sqrt_neg_inv_four {D : ℂ} (hD : D ≠ 0) :
    ∃ rho : ℂ, rho ≠ 0 ∧ rho ^ 2 = -(1 / (4 * D)) := by
  let w : ℂ := -(1 / (4 * D)); let r : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_le : |w.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  let u : ℝ := Real.sqrt ((r + w.re) / 2); let s : ℝ := Real.sqrt ((r - w.re) / 2)
  have hu2 : u ^ 2 = (r + w.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).1])
  have hs2 : s ^ 2 = (r - w.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).2])
  have hus : u * s = |w.im| / 2 := by
    have h := congrArg Real.sqrt (show (u * s) ^ 2 = (w.im / 2) ^ 2 by
      calc (u * s) ^ 2 = ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [mul_pow, hu2, hs2]
        _ = (w.im / 2) ^ 2 := by linear_combination hr2 / 4)
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_sq_eq_abs, abs_div, Nat.abs_ofNat] at h
  have hrho2 : (⟨u, if 0 ≤ w.im then s else -s⟩ : ℂ) ^ 2 = w := Complex.ext
    (by split_ifs <;> simp [sq] <;> linarith)
    (by split_ifs with him
        · simp [sq]; rw [abs_of_nonneg him] at hus; linarith
        · push Not at him; simp [sq]; rw [abs_of_neg him] at hus; linarith)
  exact ⟨⟨u, if 0 ≤ w.im then s else -s⟩,
    fun h0 ↦ by rw [h0] at hrho2; simp [w, hD] at hrho2, hrho2⟩
private theorem thm_4_2_caseB2 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (hfe_sq : ¬EqOnMulSquare (evenPart σ f))
    {lam mu : ℂ} (hhe : evenPart σ h = lam • evenPart σ f)
    (heq000 : oddPart σ g + lam • oddPart σ h = mu • oddPart σ f)
    (hge_eq : evenPart σ g = (-mu) • evenPart σ f) (hfo_sq : EqOnMulSquare (oddPart σ f))
    (hD : lam ^ 2 - 2 * mu ≠ 0)
    (heq14 : ∀ x y : S, evenPart σ f (x * y) + evenPart σ f (σ y * x) =
      2 * (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y)
    (heq140 : ∀ x y : S, evenPart σ f (x * σ y) =
      (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y +
      2 * mu * oddPart σ f x * oddPart σ f y - lam * oddPart σ f x * oddPart σ h y -
      lam * oddPart σ h x * oddPart σ f y + oddPart σ h x * oddPart σ h y) :
    IsThm42Form σ f g h := by
  generalize hD_def : lam ^ 2 - 2 * mu = D at hD heq14 heq140
  have hD0 : D ≠ 0 := hD; have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hD0
  have heq42 : ∀ x y : S, evenPart σ f (x * y) =
      D * (evenPart σ f x * evenPart σ f y + oddPart σ f x * oddPart σ f y) -
      (lam * oddPart σ f x - oddPart σ h x) * (lam * oddPart σ f y - oddPart σ h y) := fun x y ↦ by
    have h1 := heq140 x (σ y); rw [hσ y, isInvolutionEven_evenPart hσ f y,
      isInvolutionOdd_oddPart hσ f y, isInvolutionOdd_oddPart hσ h y] at h1
    linear_combination h1 + oddPart σ f x * oddPart σ f y * hD_def
  let F : S → ℂ := lam • oddPart σ f - oddPart σ h
  have heq43_raw : ∀ x y : S, evenPart σ f (x * y) - evenPart σ f (x * σ y) =
      2 * D * oddPart σ f x * oddPart σ f y - 2 * F x * F y := fun x y ↦ by
    have h1 := heq42 x y; have h2 := heq140 x y; simp only [F, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 ⊢; linear_combination h1 - h2 + oddPart σ f x * oddPart σ f y * hD_def
  obtain ⟨m, hm, hm_rep⟩ := (show IsTwistedDAlembert σ (D • evenPart σ f) from fun x y ↦ by
    have h1 := heq14 x y; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination D * h1).exists_isSemigroupMultiplicative hσ
  have hfe_m : evenPart σ f = (1 / (2 * D)) • (m + starMap σ m) := funext fun x ↦ by
    have hx := hm_rep x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hx ⊢
    field_simp [h2D]; linear_combination 2 * hx
  have hm_ne : m ≠ 0 := fun hm0 ↦ hfe_sq fun x y ↦ by rw [hfe_m]; simp [hm0]
  have hprop1 : ∀ {u v : S → ℂ} {A B : ℂ}, A ≠ 0 →
      (∀ x y : S, A * u x * u y = B * v x * v y) → ∀ {x₀ : S}, u x₀ ≠ 0 →
      u = ((B * v x₀) / (A * u x₀)) • v := fun {u v A B} hA heq x₀ hx₀ ↦ funext fun y ↦ by
    have hc := div_mul_cancel₀ (B * v x₀) (mul_ne_zero hA hx₀)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (mul_ne_zero hA hx₀) (by linear_combination heq x₀ y - v y * hc)
  by_cases hm_symm : m = starMap σ m
  · have hfe_m1 : evenPart σ f = (1 / D) • m := funext fun x ↦ by
      have hx := congrFun hfe_m x; have hmx : m (σ x) = m x := (congrFun hm_symm x).symm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, starMap_apply, hmx] at hx ⊢
      field_simp [h2D] at hx ⊢
      exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination hx)
    have heq50 : ∀ x y : S, D * oddPart σ f x * oddPart σ f y = 1 * F x * F y := fun x y ↦ by
      have h1 := heq43_raw x y; have hmy : m (σ y) = m y := (congrFun hm_symm y).symm
      rw [hfe_m1] at h1; simp only [Pi.smul_apply, smul_eq_mul, hm x y, hm x (σ y), hmy] at h1
      linear_combination -h1 / 2
    by_cases hfo0 : oddPart σ f = 0
    · have hF0 : F = 0 := funext fun x ↦ mul_self_eq_zero.mp (by
        have h1 := heq50 x x; rw [hfo0] at h1; simp only [Pi.zero_apply, mul_zero, one_mul] at h1
        exact h1.symm)
      have hho0 : oddPart σ h = 0 := funext fun x ↦ by
        have hx := congrFun hF0 x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, F, hfo0, mul_zero, zero_sub, neg_eq_zero] at hx; exact hx
      have hgo0 : oddPart σ g = 0 := funext fun x ↦ by
        have hx := congrFun heq000 x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, hfo0, hho0, mul_zero, add_zero] at hx; exact hx
      right; left; let c : ℂ := D / 2
      refine ⟨m, 0, lam, c, hm, fun _ _ ↦ by simp, hm_ne, hm_symm.symm, rfl,
        div_ne_zero hD0 two_ne_zero, ?_, ?_, ?_⟩
      · rw [eq_evenPart_of_oddPart_eq_zero σ hfo0, hfe_m1]; ext x
        simp only [Pi.smul_apply, smul_eq_mul, sub_zero, c]; field_simp [hD0]
      · rw [eq_evenPart_of_oddPart_eq_zero σ hgo0, hge_eq, hfe_m1]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, c]
        field_simp [hD0]; linear_combination 2 * m x * hD_def
      · rw [eq_evenPart_of_oddPart_eq_zero σ hho0, hhe, hfe_m1]; ext x
        simp only [Pi.smul_apply, smul_eq_mul, sub_zero, c]; field_simp [hD0]
    · obtain ⟨x₀, hfox₀⟩ := exists_apply_ne_zero hfo0
      have hFx₀ : F x₀ ≠ 0 := fun hF0 ↦ by
        have h1 := heq50 x₀ x₀; rw [hF0] at h1
        exact mul_ne_zero (mul_ne_zero hD0 hfox₀) hfox₀ (by simpa using h1)
      generalize hgamma_def : (1 * F x₀) / (D * oddPart σ f x₀) = gamma
      have hgamma0 : gamma ≠ 0 := by
        rw [← hgamma_def]; exact div_ne_zero (mul_ne_zero one_ne_zero hFx₀) (mul_ne_zero hD0 hfox₀)
      have hfo_gamma : oddPart σ f = gamma • F := by
        rw [← hgamma_def]; exact hprop1 hD0 heq50 hfox₀
      obtain ⟨rho, hrho0, hrho2⟩ := exists_sqrt_neg_inv_four hD0
      let k : S → ℂ := oddPart σ f; generalize heta_def : (lam * gamma - 1) / gamma = eta
      have hho_eta : oddPart σ h = eta • k := funext fun x ↦ mul_left_cancel₀ hgamma0 (by
        have hx := congrFun hfo_gamma x; have he_eq := div_mul_cancel₀ (lam * gamma - 1) hgamma0
        rw [heta_def] at he_eq; dsimp only [F, k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination hx - oddPart σ f x * he_eq)
      have hquad : eta ^ 2 - 2 * lam * eta + 2 * mu = 0 := by
        have h1 := heq50 x₀ x₀; dsimp only [F] at h1; rw [hho_eta, ← hD_def] at h1
        dsimp only [k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
        exact (mul_eq_zero.mp (show (eta ^ 2 - 2 * lam * eta + 2 * mu) *
          (oddPart σ f x₀ * oddPart σ f x₀) = 0 by linear_combination -h1)).resolve_right
          (mul_ne_zero hfox₀ hfox₀)
      have hgo_eta : oddPart σ g = (-(eta ^ 2 / 2)) • k := funext fun x ↦ by
        have hx := congrFun heq000 x; rw [hho_eta] at hx
        simp only [k, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        field_simp; linear_combination 2 * hx + oddPart σ f x * hquad
      rw [← hD_def] at hD hrho2 hfe_m; left
      refine ⟨m, k, lam, mu, rho, eta, hm, hm_ne, isInvolutionOdd_oddPart hσ f,
        (isChiAdditive_zero_iff_eq_zero_on_mul k).mpr hfo_sq, hD, hrho0, hrho2,
        fun _ ↦ ?_, fun hne ↦ absurd hm_symm hne,
        by rw [← evenPart_add_oddPart_fun σ f, hfe_m], ?_, ?_⟩
      · by_cases heta0 : eta = 0
        · have hmu0 : mu = 0 := by have h1 := hquad; rw [heta0] at h1; linear_combination h1 / 2
          exact Or.inr ⟨heta0, hmu0, fun hl0 ↦ hD (by simp [hl0, hmu0])⟩
        · exact Or.inl ⟨hquad, heta0⟩
      · rw [eq_of_even_odd_eq σ hge_eq hgo_eta, hfe_m, sub_eq_zero.mpr hm_symm]; ext x
        simp; field_simp [mul_ne_zero two_ne_zero hD]; ring
      · rw [eq_of_even_odd_eq σ hhe hho_eta, hfe_m, sub_eq_zero.mpr hm_symm]; ext x
        simp; field_simp [mul_ne_zero two_ne_zero hD]
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, m z₀ - starMap σ m z₀ ≠ 0 := by
      by_contra! h0; exact hm_symm (funext fun z ↦ sub_eq_zero.mp (h0 z))
    obtain ⟨x₀, y₀, hx₀y₀⟩ : ∃ x₀ y₀ : S, m (x₀ * y₀) - starMap σ m (x₀ * y₀) ≠ 0 := by
      by_contra! h0; exact hm_symm (eq_of_isSemigroupMultiplicative_eq_on_mul hm
        (IsSemigroupMultiplicative.starMap hm) fun x y ↦ sub_eq_zero.mp (h0 x y))
    have heq45 : ∀ x y z : S, (-4 * D) * F (x * y) * F z =
        1 * (m (x * y) - starMap σ m (x * y)) * (m z - starMap σ m z) := fun x y z ↦ by
      have h1 := heq43_raw (x * y) z; rw [hfo_sq x y, hfe_m] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, starMap_apply, map_mul, hσ z,
        hm (x * y) z, hm (x * y) (σ z), hm (σ x * σ y) (σ z), hm (σ x * σ y) z, mul_zero,
        zero_mul, zero_sub] at h1 ⊢; field_simp [h2D] at h1 ⊢; linear_combination -h1
    have hFx₀y₀ : F (x₀ * y₀) ≠ 0 := fun hF0 ↦ by
      have h1 := heq45 x₀ y₀ z₀; rw [hF0] at h1; simp only [mul_zero, zero_mul] at h1
      exact mul_ne_zero hx₀y₀ hz₀ (by linear_combination -h1)
    have h4D : -4 * D ≠ 0 := mul_ne_zero (by norm_num) hD0
    generalize hrho_def : (1 * (m (x₀ * y₀) - starMap σ m (x₀ * y₀))) / (-4 * D * F (x₀ * y₀)) = rho
    have hrho0 : rho ≠ 0 := by
      rw [← hrho_def]; exact div_ne_zero (mul_ne_zero one_ne_zero hx₀y₀) (mul_ne_zero h4D hFx₀y₀)
    have hF_rho : F = rho • (m - starMap σ m) := funext fun y ↦ mul_left_cancel₀
      (mul_ne_zero h4D hFx₀y₀) (by
        have hc := div_mul_cancel₀ (1 * (m (x₀ * y₀) - starMap σ m (x₀ * y₀)))
          (mul_ne_zero h4D hFx₀y₀)
        rw [hrho_def] at hc; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination heq45 x₀ y₀ y - (m y - starMap σ m y) * hc)
    have hfo_rel : ∀ x y : S, (2 * D) * oddPart σ f x * oddPart σ f y =
        (1 / (2 * D) + 2 * rho ^ 2) * (m x - starMap σ m x) * (m y - starMap σ m y) := fun x y ↦ by
      have h1 := heq43_raw x y; rw [hfe_m, hF_rho] at h1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply, map_mul,
        hσ y, hm x y, hm (σ x) (σ y), hm x (σ y), hm (σ x) y] at h1 ⊢
      field_simp [h2D] at h1 ⊢; linear_combination -h1
    have hfo0 : oddPart σ f = 0 := by
      by_contra hfo_ne; obtain ⟨x₁, hx₁⟩ := exists_apply_ne_zero hfo_ne
      have hm1 : 2 * D * oddPart σ f x₁ ≠ 0 := mul_ne_zero h2D hx₁
      have hmx₁ : m x₁ - starMap σ m x₁ ≠ 0 := fun hmx0 ↦ by
        have h1 := hfo_rel x₁ x₁; rw [hmx0] at h1; exact mul_ne_zero hm1 hx₁ (by simpa using h1)
      generalize ha_def : ((1 / (2 * D) + 2 * rho ^ 2) * (m x₁ - starMap σ m x₁)) /
        (2 * D * oddPart σ f x₁) = a
      have ha0 : a ≠ 0 := fun ha ↦ by
        rw [← ha_def] at ha; have h1 := hfo_rel x₁ x₁
        rw [(div_eq_zero_iff.mp ha).resolve_right hm1] at h1
        simp only [zero_mul] at h1; exact mul_ne_zero hm1 hx₁ h1
      have hfo_a : oddPart σ f = a • (m - starMap σ m) := by
        rw [← ha_def]; exact hprop1 h2D hfo_rel hx₁
      have hs_m_ne : starMap σ m ≠ 0 :=
        fun h0 ↦ hm_ne (starMap_injective hσ (h0.trans (starMap_zero σ).symm))
      apply hm_ne; ext y
      have hc := (eq_zero_of_isSemigroupMultiplicative_pair (a := a * m y) (b := -a * m (σ y))
        hm (IsSemigroupMultiplicative.starMap hm) hm_ne hs_m_ne hm_symm (funext fun x ↦ by
          have h1 := hfo_sq x y; rw [hfo_a] at h1
          simp only [starMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, map_mul, hm x y, hm (σ x) (σ y)] at h1 ⊢; linear_combination h1)).1
      simp only [Pi.zero_apply]; exact (mul_eq_zero.mp hc).resolve_left ha0
    have hrho2 : rho ^ 2 = -(1 / (4 * D)) := by
      have h1 := hfo_rel z₀ z₀; rw [hfo0] at h1; simp only [Pi.zero_apply, mul_zero] at h1
      have hcoef := (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hz₀)).resolve_right hz₀
      field_simp [h2D, mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hD0] at hcoef ⊢
      linear_combination hcoef
    have hho_rho : oddPart σ h = (-rho) • (m - starMap σ m) := funext fun x ↦ by
      have hx := congrFun hF_rho x; simp [F, hfo0] at hx ⊢; linear_combination -hx
    have hgo_rho : oddPart σ g = (lam * rho) • (m - starMap σ m) := funext fun x ↦ by
      have hx := congrFun heq000 x; simp [hfo0, hho_rho] at hx ⊢; linear_combination hx
    rw [← hD_def] at hD hrho2 hfe_m; left
    refine ⟨m, 0, lam, mu, rho, 0, hm, hm_ne, isInvolutionOdd_zero σ,
      IsChiAdditive.zero (fun _ _ ↦ (zero_mul (0 : ℂ)).symm), hD, hrho0, hrho2,
      fun heq' ↦ absurd heq' hm_symm, fun _ ↦ rfl,
      by rw [← evenPart_add_oddPart_fun σ f, hfe_m, hfo0], ?_, ?_⟩
    · rw [eq_of_even_odd_eq σ hge_eq hgo_rho, hfe_m]; ext x
      simp; field_simp [mul_ne_zero two_ne_zero hD]
    · rw [eq_of_even_odd_eq σ hhe hho_rho, hfe_m]; ext x
      simp; field_simp [mul_ne_zero two_ne_zero hD]; ring
/-- **Theorem 4.2**: Let `S` be a semigroup with involutive automorphism `σ`.
A triple `(f, g, h)` solves with `evenPart σ h` proportional to `evenPart σ f`
and `evenPart σ f` not vanishing identically on $S^2$ if and only if `(f, g, h)` belongs to one
of the six solution families `(A)–(F)` in `IsThm42Form`. -/
theorem thm_4_2 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) (f g h : S → ℂ) :
    (IsGenCosineSine σ f g h ∧ (∃ c : ℂ, evenPart σ h = c • evenPart σ f) ∧
      ¬EqOnMulSquare (evenPart σ f)) ↔ IsThm42Form σ f g h := by
  constructor
  · rintro ⟨heq, ⟨lam, hhe⟩, hfe_sq⟩
    obtain ⟨mu, heq000, ⟨hfo0, hgo_eq, heq_minus11⟩ | ⟨hge_eq, hfo_sq, heq14, heq140⟩⟩ :=
      lem_3_5 hσ heq hfe_sq hhe
    · exact thm_4_2_caseA hσ hfe_sq hhe hfo0 hgo_eq heq_minus11
    · by_cases hD0 : lam ^ 2 - 2 * mu = 0
      · exact thm_4_2_caseB1 hσ hfe_sq hhe heq000 hge_eq hfo_sq hD0 fun x y ↦ by
          have h1 := heq140 x (σ y); rw [hσ y, isInvolutionEven_evenPart hσ f y,
            isInvolutionOdd_oddPart hσ f y, isInvolutionOdd_oddPart hσ h y] at h1
          linear_combination h1
      · exact thm_4_2_caseB2 hσ hfe_sq hhe heq000 hge_eq hfo_sq hD0 heq14 heq140
  · exact thm_4_2_converse hσ
end Theorem42
section Witnesses
/-- Nonzero pairs of natural numbers under componentwise addition. -/
abbrev PosPair := {p : ℕ × ℕ // 0 < p.1 + p.2}
/-- Semigroup structure on `PosPair` induced by componentwise addition. -/
instance instSemigroupPosPair : Semigroup PosPair where
  mul a b := ⟨(a.1.1 + b.1.1, a.1.2 + b.1.2), by omega⟩
  mul_assoc a b c := Subtype.ext (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
/-- Coordinate-swap involutive semigroup automorphism on `PosPair`. -/
def swapPosPair : PosPair →ₙ* PosPair where
  toFun a := ⟨(a.1.2, a.1.1), by omega⟩
  map_mul' _ _ := Subtype.ext (Prod.ext rfl rfl)
/-- Non-degenerate intended-domain witness for `thm_4_1` (family `(B)` with `f ≠ 0`, `lam = 1`)
on the semigroup of positive lattice pairs under coordinate swap. -/
theorem thm_4_1_witness :
    ∃ (f g h : PosPair → ℂ), f ≠ 0 ∧ IsGenCosineSine swapPosPair f g h ∧
      (∃ c : ℂ, evenPart swapPosPair h = c • evenPart swapPosPair f) ∧
      EqOnMulSquare (evenPart swapPosPair f) ∧ IsThm41Form f g h := by
  let f : PosPair → ℂ := fun a ↦
    if a.1.1 + a.1.2 = 1 then (if a.1.1 = 1 then (1 : ℂ) else -1) else 0
  let g : PosPair → ℂ := (-(1 ^ 2 / 2 : ℂ)) • f; let h : PosPair → ℂ := (1 : ℂ) • f
  have hf_ne : f ≠ 0 := fun hf0 ↦ by have h1 := congrFun hf0 ⟨(1, 0), by omega⟩; simp [f] at h1
  have hf_sq : EqOnMulSquare f := fun a b ↦ by
    have ha := a.2; have hb := b.2
    have hne : (a * b).1.1 + (a * b).1.2 ≠ 1 := by dsimp [HMul.hMul, Mul.mul]; omega
    simp [f, hne]
  have hform : IsThm41Form f g h := Or.inr ⟨hf_ne, hf_sq, 1, rfl, rfl⟩
  obtain ⟨heq, hex, hfe_sq⟩ :=
    (thm_4_1 (σ := swapPosPair) (fun a ↦ Subtype.ext (Prod.ext rfl rfl)) f g h).mpr hform
  exact ⟨f, g, h, hf_ne, heq, hex, hfe_sq, hform⟩
/-- Coordinate-swap involutive semigroup automorphism on `Multiplicative (ℕ × ℕ)`. -/
def swapNatPair : Multiplicative (ℕ × ℕ) →ₙ* Multiplicative (ℕ × ℕ) where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
  map_mul' x y := by ext <;> simp
/-- Non-degenerate intended-domain witness for `thm_4_2` (family `(B)` with distinct `σ`-even
characters) on `Multiplicative (ℕ × ℕ)` equipped with coordinate swap. -/
theorem thm_4_2_witness :
    ∃ (f g h : Multiplicative (ℕ × ℕ) → ℂ), IsGenCosineSine swapNatPair f g h ∧
      (∃ c : ℂ, evenPart swapNatPair h = c • evenPart swapNatPair f) ∧
      ¬EqOnMulSquare (evenPart swapNatPair f) ∧ IsThm42Form swapNatPair f g h := by
  let mkChar (b : ℂ) (x : Multiplicative (ℕ × ℕ)) : ℂ :=
    b ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2)
  have hmul : ∀ b : ℂ, IsSemigroupMultiplicative (mkChar b) := fun b x y ↦ by
    dsimp only [mkChar]; rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ← pow_add]; ring_nf
  have h12 : mkChar 2 ≠ mkChar 3 :=
    fun heq ↦ by have h1 := congrFun heq (Multiplicative.ofAdd (1, 0)); simp [mkChar] at h1
  let f := (1 / (2 * (1 : ℂ))) • (mkChar 2 - mkChar 3)
  let g := ((2 * (1 : ℂ) - 1 ^ 2) / (4 * 1)) • mkChar 2 +
    ((2 * (1 : ℂ) + 1 ^ 2) / (4 * 1)) • mkChar 3
  let h := ((1 : ℂ) / (2 * 1)) • (mkChar 2 - mkChar 3)
  have hform : IsThm42Form swapNatPair f g h := Or.inr (Or.inl ⟨mkChar 2, mkChar 3, 1, 1,
    hmul 2, hmul 3, h12, by ext x; simp [mkChar, swapNatPair, add_comm],
    by ext x; simp [mkChar, swapNatPair, add_comm], one_ne_zero, rfl, rfl, rfl⟩)
  obtain ⟨heq, hex, hfe_sq⟩ := (thm_4_2 (fun x ↦ by ext <;> rfl) f g h).mpr hform
  exact ⟨f, g, h, heq, hex, hfe_sq, hform⟩
end Witnesses
end Papers.arxiv_2312_05285
