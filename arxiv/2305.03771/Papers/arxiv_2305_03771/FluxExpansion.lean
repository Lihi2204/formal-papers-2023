module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v2), https://arxiv.org/abs/2305.03771v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03771.FluxExpansionEt
public import Papers.arxiv_2305_03771.PostNewtonianEvolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Horizon Flux Expansions in Initial Eccentricity and Frequency

Formalizes Section 6 (Equations (41)–(49)) of Sayak Datta,
*Horizon fluxes of binary black holes in eccentric orbits* (`arXiv:2305.03771v2`), under
standard Lean axioms:
- Verbatim Eqs. (41)–(49) (`nonSpinningM*`, `spinningM*`, `spinningJ*`, and full flux
  formulas), exact `B₀ = 0` 1.5PN identity, and repaired fourth-order expressions restoring
  the omitted `-B(ξ_{ϕ,0})` initial-condition term.
- Initial-eccentricity `O(e₀^6)` flux expansions along solutions of the perturbed
  eccentricity ODE and 1.5PN `O(ξ_ϕ^{4/3})` consistency with the repaired coefficients.
- Formal counterexample and repair theorems for the omitted `-B(ξ_{ϕ,0})` term in
  Eqs. (47)–(49) (wrong boundary limits `87731/912`, `13641/608`, `-655/608 < 0`, concrete
  rational witness, and repaired consistency) plus joint physical-domain non-vacuity.
-/

public section

namespace Papers.arxiv_2305_03771

open Filter Set
open scoped Asymptotics Topology

/-! ## Private 1.5PN and Real-Power Helpers -/

private lemma t_mul_O {α : Type*} {l : Filter α} {f g h : α → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hg : g =O[l] h) : (fun x ↦ f x * g x) =O[l] h :=
  ((hf.isBigO_one ℝ).mul hg).congr_right fun _ ↦ one_mul _
private lemma tendsto_rpow_pos_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ p) (𝓝[>] 0) (𝓝 0) := by simpa [Real.zero_rpow hp.ne'] using
  (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
private lemma isBigO_rpow_le_rpow {p q : ℝ} (hpq : q ≤ p) :
    (fun ξ : ℝ ↦ ξ ^ p) =O[𝓝[>] 0] fun ξ ↦ ξ ^ q := Asymptotics.isBigO_iff.mpr ⟨1,
  Eventually.mono (Ioo_mem_nhdsGT one_pos) fun ξ h ↦ by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)] using
      Real.rpow_le_rpow_of_exponent_ge h.1 h.2.le hpq⟩
private noncomputable def pn15Poly (c₀ c₂ c₃ ξϕ : ℝ) : ℝ := c₀ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ
private abbrev IsPN15 (f : ℝ → ℝ) (c₀ c₂ c₃ : ℝ) : Prop :=
  (fun ξϕ ↦ f ξϕ - pn15Poly c₀ c₂ c₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)
private lemma tendsto_pn15Poly (c₀ c₂ c₃ : ℝ) : Tendsto (pn15Poly c₀ c₂ c₃) (𝓝[>] 0) (𝓝 c₀) := by
  change Tendsto (fun x ↦ pn15Poly c₀ c₂ c₃ x) (𝓝[>] 0) (𝓝 c₀)
  simpa [pn15Poly] using ((tendsto_const_nhds.add ((tendsto_rpow_pos_of_pos (p := 2 / 3)
    (by norm_num)).const_mul c₂)).add (((continuous_id.tendsto 0).const_mul c₃).mono_left
    nhdsWithin_le_nhds))
private lemma isBigO_pn15_of_eq {f : ℝ → ℝ} {c₀ c₂ c₃ : ℝ}
    (hf : ∀ ξϕ, f ξϕ = pn15Poly c₀ c₂ c₃ ξϕ) : IsPN15 f c₀ c₂ c₃ :=
  (Asymptotics.isBigO_zero _ _).congr_left fun ξϕ ↦ by simp only [hf ξϕ, sub_self]
private lemma isPN15_Q {q r : ℝ} {Q : ℝ → ℝ} (hQ : ∀ ξϕ, Q ξϕ = q * (1 - r * ξϕ ^ (2 / 3 : ℝ))) :
    IsPN15 Q q (-(q * r)) 0 := isBigO_pn15_of_eq fun _ ↦ by rw [hQ]; simp only [pn15Poly]; ring
private lemma isBigO_pn15_const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃) :
    IsPN15 (fun ξϕ ↦ c * f ξϕ) (c * a₀) (c * a₂) (c * a₃) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma tendsto_pn15 {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃) :
    Tendsto f (𝓝[>] 0) (𝓝 a₀) := by simpa using
  (hf.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add (tendsto_pn15Poly a₀ a₂ a₃)
private lemma isBigO_pn15_mul {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃)
    (hg : IsPN15 g b₀ b₂ b₃) : IsPN15 (fun ξϕ ↦ f ξϕ * g ξϕ) (a₀ * b₀) (a₀ * b₂ + a₂ * b₀)
      (a₀ * b₃ + a₃ * b₀) :=
  have ht (x y : ℝ) : (fun ξϕ ↦ x * ξϕ ^ (2 / 3 : ℝ) + y * ξϕ) =O[𝓝[>] 0] fun ξϕ ↦
      ξϕ ^ (2 / 3 : ℝ) := ((Asymptotics.isBigO_refl _ _).const_mul_left x).add
    (((isBigO_rpow_le_rpow (by norm_num : (2 / 3 : ℝ) ≤ 1)).congr_left
      fun _ ↦ Real.rpow_one _).const_mul_left y)
  ((((hf.mul ((tendsto_pn15 hg).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add
    ((((tendsto_pn15Poly a₀ a₂ a₃).isBigO_one ℝ).mul hg).congr_right fun _ ↦ one_mul _)).add
    (((ht a₂ a₃).mul (ht b₂ b₃)).trans ((Asymptotics.isBigO_refl _ _).congr' (Eventually.mono
    self_mem_nhdsWithin fun _ hξ ↦ by dsimp only; rw [← Real.rpow_add hξ]; norm_num)
    EventuallyEq.rfl))).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma tendsto_of_sub_Q_isBigO {f g : ℝ → ℝ} (c₀ c₂ : ℝ)
    (hd : (fun ξϕ ↦ f ξϕ - g ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : ∀ ξϕ, g ξϕ = c₀ * (1 - c₂ * ξϕ ^ (2 / 3 : ℝ))) : Tendsto f (𝓝[>] 0) (𝓝 c₀) := by
  simpa using (hd.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add
    (tendsto_pn15 (isPN15_Q hg))

/-! ## Section 6 (Eqs. 41–49): Initial-Eccentricity Coefficients and Repaired Fluxes -/

/-- Zeroth-order non-spinning mass coefficient `ℳ₀(ξ_ϕ)` (Eq. 44). -/
noncomputable def nonSpinningM0 (ξϕ : ℝ) : ℝ := 1 - 18 * ξϕ ^ (2 / 3 : ℝ)
theorem nonSpinningM0_def : nonSpinningM0 = fun ξϕ ↦ 1 - 18 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem nonSpinningM0_apply (ξϕ : ℝ) :
    nonSpinningM0 ξϕ = 1 - 18 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- Zeroth-order spinning mass coefficient `ℳ_{χ0}(ξ_ϕ)` (Eq. 44). -/
noncomputable def spinningM0 (ξϕ : ℝ) : ℝ := 1 - 15 * ξϕ ^ (2 / 3 : ℝ)
theorem spinningM0_def : spinningM0 = fun ξϕ ↦ 1 - 15 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem spinningM0_apply (ξϕ : ℝ) :
    spinningM0 ξϕ = 1 - 15 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- Zeroth-order spinning angular momentum coefficient `𝒥₀(ξ_ϕ)` (Eq. 44). -/
noncomputable def spinningJ0 (ξϕ : ℝ) : ℝ := 1 - 12 * ξϕ ^ (2 / 3 : ℝ)
theorem spinningJ0_def : spinningJ0 = fun ξϕ ↦ 1 - 12 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem spinningJ0_apply (ξϕ : ℝ) :
    spinningJ0 ξϕ = 1 - 12 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- Second-order non-spinning mass coefficient `ℳ₂(η, A₀, ξ_ϕ)` (Eq. 45). -/
noncomputable def nonSpinningM2 (η A0 ξϕ : ℝ) : ℝ := 23 / (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
  (1 + (197 * η / 36 - 500615 / 23184) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72)
theorem nonSpinningM2_def : nonSpinningM2 = fun η A0 ξϕ ↦ 23 / (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
    (1 + (197 * η / 36 - 500615 / 23184) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72) := by rfl
@[simp, grind =] theorem nonSpinningM2_apply (η A0 ξϕ : ℝ) : nonSpinningM2 η A0 ξϕ = 23 /
    (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) * (1 + (197 * η / 36 - 500615 / 23184) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 72) := by rfl
/-- Second-order spinning mass coefficient `ℳ_{χ2}(η, A₀, ξ_ϕ)` (Eq. 45). -/
noncomputable def spinningM2 (η A0 ξϕ : ℝ) : ℝ := 27 / (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
  (1 + (197 * η / 36 - 19073 / 1008) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72)
theorem spinningM2_def : spinningM2 = fun η A0 ξϕ ↦ 27 / (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
    (1 + (197 * η / 36 - 19073 / 1008) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72) := by rfl
@[simp, grind =] theorem spinningM2_apply (η A0 ξϕ : ℝ) : spinningM2 η A0 ξϕ = 27 /
    (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) * (1 + (197 * η / 36 - 19073 / 1008) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 72) := by rfl
/-- Second-order spinning angular momentum coefficient `𝒥₂(η, A₀, ξ_ϕ)` (Eq. 45). -/
noncomputable def spinningJ2 (η A0 ξϕ : ℝ) : ℝ := 15 / (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
  (1 + (197 * η / 36 - 82709 / 5040) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72)
theorem spinningJ2_def : spinningJ2 = fun η A0 ξϕ ↦ 15 / (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) *
    (1 + (197 * η / 36 - 82709 / 5040) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72) := by rfl
@[simp, grind =] theorem spinningJ2_apply (η A0 ξϕ : ℝ) : spinningJ2 η A0 ξϕ = 15 /
    (2 * A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) * (1 + (197 * η / 36 - 82709 / 5040) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 72) := by rfl
/-- Verbatim fourth-order non-spinning mass coefficient `ℳ₄` (Eq. 47, omits `-B(ξ_{ϕ,0})`). -/
noncomputable def nonSpinningM4Paper (η A0 A20 ξϕ : ℝ) : ℝ := (164160 * A20 - 76429 * A0 ^ 2) /
  (912 * A20 * A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^ (2 / 3 : ℝ) * (A0 ^ 2 * (7495962292 * η -
  21399813257) - 853632 * A20 * (27580 * η - 65573)) / (13104 * (76429 * A0 ^ 2 - 164160 * A20))
  - Real.pi * ξϕ * (83571719 * A0 ^ 2 - 247553280 * A20) / (144 * (76429 * A0 ^ 2 - 164160 *
  A20)))
theorem nonSpinningM4Paper_def : nonSpinningM4Paper = fun η A0 A20 ξϕ ↦ (164160 * A20 - 76429 *
    A0 ^ 2) / (912 * A20 * A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^ (2 / 3 : ℝ) * (A0 ^ 2 *
    (7495962292 * η - 21399813257) - 853632 * A20 * (27580 * η - 65573)) / (13104 * (76429 *
    A0 ^ 2 - 164160 * A20)) - Real.pi * ξϕ * (83571719 * A0 ^ 2 - 247553280 * A20) / (144 *
    (76429 * A0 ^ 2 - 164160 * A20))) := by rfl
@[simp, grind =] theorem nonSpinningM4Paper_apply (η A0 A20 ξϕ : ℝ) : nonSpinningM4Paper η A0 A20
    ξϕ = (164160 * A20 - 76429 * A0 ^ 2) / (912 * A20 * A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^
    (2 / 3 : ℝ) * (A0 ^ 2 * (7495962292 * η - 21399813257) - 853632 * A20 * (27580 * η - 65573)) /
    (13104 * (76429 * A0 ^ 2 - 164160 * A20)) - Real.pi * ξϕ * (83571719 * A0 ^ 2 - 247553280 *
    A20) / (144 * (76429 * A0 ^ 2 - 164160 * A20))) := by rfl
/-- Verbatim fourth-order spinning mass coefficient `ℳ_{χ4}` (Eq. 48, omits `-B(ξ_{ϕ,0})`). -/
noncomputable def spinningM4Paper (η A0 A20 ξϕ : ℝ) : ℝ := 3 * (14516 * A20 - 9969 * A0 ^ 2) /
  (608 * A0 ^ 4 * A20 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^ (2 / 3 : ℝ) * (3 * A0 ^ 2 * (325911404 * η
  - 814097391) + 1976 * A20 * (2277383 - 1053556 * η)) / (13104 * (9969 * A0 ^ 2 - 14516 * A20))
  - Real.pi * ξϕ * (10900659 * A0 ^ 2 - 21890128 * A20) / (144 * (9969 * A0 ^ 2 - 14516 * A20)))
theorem spinningM4Paper_def : spinningM4Paper = fun η A0 A20 ξϕ ↦ 3 * (14516 * A20 - 9969 *
    A0 ^ 2) / (608 * A0 ^ 4 * A20 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^ (2 / 3 : ℝ) * (3 * A0 ^ 2 *
    (325911404 * η - 814097391) + 1976 * A20 * (2277383 - 1053556 * η)) / (13104 * (9969 * A0 ^ 2
    - 14516 * A20)) - Real.pi * ξϕ * (10900659 * A0 ^ 2 - 21890128 * A20) / (144 * (9969 * A0 ^ 2
    - 14516 * A20))) := by rfl
@[simp, grind =] theorem spinningM4Paper_apply (η A0 A20 ξϕ : ℝ) : spinningM4Paper η A0 A20 ξϕ =
    3 * (14516 * A20 - 9969 * A0 ^ 2) / (608 * A0 ^ 4 * A20 * ξϕ ^ (38 / 9 : ℝ)) * (1 + ξϕ ^
    (2 / 3 : ℝ) * (3 * A0 ^ 2 * (325911404 * η - 814097391) + 1976 * A20 * (2277383 -
    1053556 * η)) / (13104 * (9969 * A0 ^ 2 - 14516 * A20)) - Real.pi * ξϕ * (10900659 * A0 ^ 2
    - 21890128 * A20) / (144 * (9969 * A0 ^ 2 - 14516 * A20))) := by rfl
/-- Verbatim fourth-order angular momentum coefficient `𝒥₄` (Eq. 49, omits `-B(ξ_{ϕ,0})`). -/
noncomputable def spinningJ4Paper (η A0 A20 ξϕ : ℝ) : ℝ := 189 / (4 * A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ))
  * (5 / 9 - 16615 * A0 ^ 2 / (28728 * A20)) * (1 + ξϕ ^ (2 / 3 : ℝ) * (A0 ^ 2 * (1629557020 * η -
  3523760411) - 82992 * A20 * (27580 * η - 54197)) / (65520 * (3323 * A0 ^ 2 - 3192 * A20)) - 7 *
  Real.pi * ξϕ * (519079 * A0 ^ 2 - 687648 * A20) / (144 * (3323 * A0 ^ 2 - 3192 * A20)))
theorem spinningJ4Paper_def : spinningJ4Paper = fun η A0 A20 ξϕ ↦ 189 / (4 * A0 ^ 4 *
    ξϕ ^ (38 / 9 : ℝ)) * (5 / 9 - 16615 * A0 ^ 2 / (28728 * A20)) * (1 + ξϕ ^ (2 / 3 : ℝ) *
    (A0 ^ 2 * (1629557020 * η - 3523760411) - 82992 * A20 * (27580 * η - 54197)) / (65520 *
    (3323 * A0 ^ 2 - 3192 * A20)) - 7 * Real.pi * ξϕ * (519079 * A0 ^ 2 - 687648 * A20) / (144 *
    (3323 * A0 ^ 2 - 3192 * A20))) := by rfl
@[simp, grind =] theorem spinningJ4Paper_apply (η A0 A20 ξϕ : ℝ) : spinningJ4Paper η A0 A20 ξϕ =
    189 / (4 * A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ)) * (5 / 9 - 16615 * A0 ^ 2 / (28728 * A20)) * (1 + ξϕ ^
    (2 / 3 : ℝ) * (A0 ^ 2 * (1629557020 * η - 3523760411) - 82992 * A20 * (27580 * η - 54197)) /
    (65520 * (3323 * A0 ^ 2 - 3192 * A20)) - 7 * Real.pi * ξϕ * (519079 * A0 ^ 2 - 687648 * A20) /
    (144 * (3323 * A0 ^ 2 - 3192 * A20))) := by rfl
/-- Repaired fourth-order non-spinning mass coefficient restoring `-2 (B₀/A₂₀) ℳ₂`. -/
noncomputable def nonSpinningM4Repaired (η A0 A20 B0 ξϕ : ℝ) : ℝ :=
  nonSpinningM4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * nonSpinningM2 η A0 ξϕ
theorem nonSpinningM4Repaired_def : nonSpinningM4Repaired = fun η A0 A20 B0 ξϕ ↦
    nonSpinningM4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * nonSpinningM2 η A0 ξϕ := by rfl
@[simp, grind =] theorem nonSpinningM4Repaired_apply (η A0 A20 B0 ξϕ : ℝ) :
    nonSpinningM4Repaired η A0 A20 B0 ξϕ = nonSpinningM4Paper η A0 A20 ξϕ -
      2 * (B0 / A20) * nonSpinningM2 η A0 ξϕ := by rfl
/-- Repaired fourth-order spinning mass coefficient restoring `-2 (B₀/A₂₀) ℳ_{χ2}`. -/
noncomputable def spinningM4Repaired (η A0 A20 B0 ξϕ : ℝ) : ℝ :=
  spinningM4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningM2 η A0 ξϕ
theorem spinningM4Repaired_def : spinningM4Repaired = fun η A0 A20 B0 ξϕ ↦
    spinningM4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningM2 η A0 ξϕ := by rfl
@[simp, grind =] theorem spinningM4Repaired_apply (η A0 A20 B0 ξϕ : ℝ) : spinningM4Repaired η A0
    A20 B0 ξϕ = spinningM4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningM2 η A0 ξϕ := by rfl
/-- Repaired fourth-order angular momentum coefficient restoring `-2 (B₀/A₂₀) 𝒥₂`. -/
noncomputable def spinningJ4Repaired (η A0 A20 B0 ξϕ : ℝ) : ℝ :=
  spinningJ4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningJ2 η A0 ξϕ
theorem spinningJ4Repaired_def : spinningJ4Repaired = fun η A0 A20 B0 ξϕ ↦
    spinningJ4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningJ2 η A0 ξϕ := by rfl
@[simp, grind =] theorem spinningJ4Repaired_apply (η A0 A20 B0 ξϕ : ℝ) : spinningJ4Repaired η A0
    A20 B0 ξϕ = spinningJ4Paper η A0 A20 ξϕ - 2 * (B0 / A20) * spinningJ2 η A0 ξϕ := by rfl
/-- Verbatim orbit-averaged non-spinning mass flux expansion (Eq. 41). -/
noncomputable def avgNonSpinningMassFluxPaper (m₁ m₂ A0 A20 e₀ ξϕ : ℝ) : ℝ :=
  32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ + e₀ ^ 2 *
  nonSpinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * nonSpinningM4Paper (symMassRatio m₁ m₂) A0
  A20 ξϕ)
theorem avgNonSpinningMassFluxPaper_def : avgNonSpinningMassFluxPaper = fun m₁ m₂ A0 A20 e₀ ξϕ ↦
    32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ + e₀ ^ 2 *
    nonSpinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * nonSpinningM4Paper (symMassRatio m₁ m₂) A0
    A20 ξϕ) := by rfl
@[simp, grind =] theorem avgNonSpinningMassFluxPaper_apply (m₁ m₂ A0 A20 e₀ ξϕ : ℝ) :
    avgNonSpinningMassFluxPaper m₁ m₂ A0 A20 e₀ ξϕ = 32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 *
    totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ + e₀ ^ 2 * nonSpinningM2 (symMassRatio m₁ m₂) A0 ξϕ +
    e₀ ^ 4 * nonSpinningM4Paper (symMassRatio m₁ m₂) A0 A20 ξϕ) := by rfl
/-- Repaired orbit-averaged non-spinning mass flux expansion (Eq. 41 with `-B₀` restored). -/
noncomputable def avgNonSpinningMassFluxRepaired (m₁ m₂ A0 A20 B0 e₀ ξϕ : ℝ) : ℝ := 32 * m₁ ^ 6 *
  m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ + e₀ ^ 2 * nonSpinningM2
  (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * nonSpinningM4Repaired (symMassRatio m₁ m₂) A0 A20 B0 ξϕ)
theorem avgNonSpinningMassFluxRepaired_def : avgNonSpinningMassFluxRepaired = fun m₁ m₂ A0 A20 B0
    e₀ ξϕ ↦ 32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ +
    e₀ ^ 2 * nonSpinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * nonSpinningM4Repaired
    (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) := by rfl
@[simp, grind =] theorem avgNonSpinningMassFluxRepaired_apply (m₁ m₂ A0 A20 B0 e₀ ξϕ : ℝ) :
    avgNonSpinningMassFluxRepaired m₁ m₂ A0 A20 B0 e₀ ξϕ = 32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 *
    totalMass m₁ m₂ ^ 8) * (nonSpinningM0 ξϕ + e₀ ^ 2 * nonSpinningM2 (symMassRatio m₁ m₂) A0 ξϕ +
    e₀ ^ 4 * nonSpinningM4Repaired (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) := by rfl
/-- Verbatim orbit-averaged spinning mass flux expansion (Eq. 42). -/
noncomputable def avgSpinningMassFluxPaper (eps m₁ m₂ A0 A20 e₀ ξϕ χ : ℝ) : ℝ :=
  -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^ 7)) *
  (spinningM0 ξϕ + e₀ ^ 2 * spinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningM4Paper
  (symMassRatio m₁ m₂) A0 A20 ξϕ)
theorem avgSpinningMassFluxPaper_def : avgSpinningMassFluxPaper = fun eps m₁ m₂ A0 A20 e₀ ξϕ χ ↦
    -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^ 7)) *
    (spinningM0 ξϕ + e₀ ^ 2 * spinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningM4Paper
    (symMassRatio m₁ m₂) A0 A20 ξϕ) := by rfl
@[simp, grind =] theorem avgSpinningMassFluxPaper_apply (eps m₁ m₂ A0 A20 e₀ ξϕ χ : ℝ) :
    avgSpinningMassFluxPaper eps m₁ m₂ A0 A20 e₀ ξϕ χ = -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 *
    χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^ 7)) * (spinningM0 ξϕ + e₀ ^ 2 * spinningM2
    (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningM4Paper (symMassRatio m₁ m₂) A0 A20 ξϕ) :=
  by rfl
/-- Repaired orbit-averaged spinning mass flux expansion (Eq. 42 with `-B₀` restored). -/
noncomputable def avgSpinningMassFluxRepaired (eps m₁ m₂ A0 A20 B0 e₀ ξϕ χ : ℝ) : ℝ := -(8 * eps *
  m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^ 7)) * (spinningM0 ξϕ +
  e₀ ^ 2 * spinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningM4Repaired
  (symMassRatio m₁ m₂) A0 A20 B0 ξϕ)
theorem avgSpinningMassFluxRepaired_def : avgSpinningMassFluxRepaired = fun eps m₁ m₂ A0 A20 B0
    e₀ ξϕ χ ↦ -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^
    7)) * (spinningM0 ξϕ + e₀ ^ 2 * spinningM2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 *
    spinningM4Repaired (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) := by rfl
@[simp, grind =] theorem avgSpinningMassFluxRepaired_apply (eps m₁ m₂ A0 A20 B0 e₀ ξϕ χ : ℝ) :
    avgSpinningMassFluxRepaired eps m₁ m₂ A0 A20 B0 e₀ ξϕ χ = -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ *
    (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * totalMass m₁ m₂ ^ 7)) * (spinningM0 ξϕ + e₀ ^ 2 * spinningM2
    (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningM4Repaired (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) :=
  by rfl
/-- Verbatim orbit-averaged spinning angular momentum flux expansion (Eq. 43). -/
noncomputable def avgSpinningAngMomFluxPaper (m₁ m₂ A0 A20 e₀ ξϕ χ : ℝ) : ℝ := -(8 * m₁ ^ 5 *
  m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) * (spinningJ0 ξϕ + e₀ ^ 2 *
  spinningJ2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Paper (symMassRatio m₁ m₂) A0 A20 ξϕ)
theorem avgSpinningAngMomFluxPaper_def : avgSpinningAngMomFluxPaper = fun m₁ m₂ A0 A20 e₀ ξϕ χ ↦
    -(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) *
    (spinningJ0 ξϕ + e₀ ^ 2 * spinningJ2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Paper
    (symMassRatio m₁ m₂) A0 A20 ξϕ) := by rfl
@[simp, grind =] theorem avgSpinningAngMomFluxPaper_apply (m₁ m₂ A0 A20 e₀ ξϕ χ : ℝ) :
    avgSpinningAngMomFluxPaper m₁ m₂ A0 A20 e₀ ξϕ χ = -(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1)
    * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) * (spinningJ0 ξϕ + e₀ ^ 2 * spinningJ2 (symMassRatio m₁
    m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Paper (symMassRatio m₁ m₂) A0 A20 ξϕ) := by rfl
/-- Repaired orbit-averaged spinning angular momentum flux expansion (Eq. 43 with `-B₀`). -/
noncomputable def avgSpinningAngMomFluxRepaired (m₁ m₂ A0 A20 B0 e₀ ξϕ χ : ℝ) : ℝ := -(8 * m₁ ^ 5
  * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) * (spinningJ0 ξϕ + e₀ ^ 2 *
  spinningJ2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Repaired (symMassRatio m₁ m₂) A0 A20
  B0 ξϕ)
theorem avgSpinningAngMomFluxRepaired_def : avgSpinningAngMomFluxRepaired = fun m₁ m₂ A0 A20 B0
    e₀ ξϕ χ ↦ -(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) *
    (spinningJ0 ξϕ + e₀ ^ 2 * spinningJ2 (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Repaired
    (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) := by rfl
@[simp, grind =] theorem avgSpinningAngMomFluxRepaired_apply (m₁ m₂ A0 A20 B0 e₀ ξϕ χ : ℝ) :
    avgSpinningAngMomFluxRepaired m₁ m₂ A0 A20 B0 e₀ ξϕ χ = -(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 *
    χ ^ 2 + 1) * ξϕ ^ 4 / (5 * totalMass m₁ m₂ ^ 6)) * (spinningJ0 ξϕ + e₀ ^ 2 * spinningJ2
    (symMassRatio m₁ m₂) A0 ξϕ + e₀ ^ 4 * spinningJ4Repaired (symMassRatio m₁ m₂) A0 A20 B0 ξϕ) :=
  by rfl
/-- Exact equality `nonSpinningM0 = nonSpinningQ0`. -/
theorem nonSpinningM0_eq_Q0 : nonSpinningM0 = nonSpinningQ0 := by
  rw [nonSpinningM0_def, nonSpinningQ0_def]
/-- Exact equality `spinningM0 = spinningMassQ0`. -/
theorem spinningM0_eq_Q0 : spinningM0 = spinningMassQ0 := by
  rw [spinningM0_def, spinningMassQ0_def]
/-- Exact equality `spinningJ0 = spinningAngMomQ0`. -/
theorem spinningJ0_eq_Q0 : spinningJ0 = spinningAngMomQ0 := by
  rw [spinningJ0_def, spinningAngMomQ0_def]

private noncomputable def pnAFactor (η ξϕ : ℝ) : ℝ :=
  pn15Poly 1 (197 * η / 72 - 2833 / 2016) (-(377 * Real.pi / 144)) ξϕ
private noncomputable def pnA2Factor (η ξϕ : ℝ) : ℝ :=
  pn15Poly 1 (197 * η / 36 - 2833 / 1008) (-(377 * Real.pi / 72)) ξϕ
private noncomputable def pnBFactor (η ξϕ : ℝ) : ℝ := pn15Poly (-(3323 / 1824))
  (-(3323 / 1824) * (19 * (576485 * η + 64718) / 5443074))
  ((3323 / 1824) * (1128011 * Real.pi / 478512)) ξϕ
private lemma pnA_eq_rpow_mul (η ξϕ : ℝ) : pnA η ξϕ = ξϕ ^ (-(19 / 18 : ℝ)) * pnAFactor η ξϕ := by
  rw [pnA_apply, pnAFactor, pn15Poly]; ring
private lemma pnA2_eq_rpow_mul (η ξϕ : ℝ) : pnA2 η ξϕ =
    ξϕ ^ (-(19 / 9 : ℝ)) * pnA2Factor η ξϕ := by rw [pnA2_apply, pnA2Factor, pn15Poly]; ring
private lemma pnB_eq_rpow_mul (η ξϕ : ℝ) : pnB η ξϕ = ξϕ ^ (-(19 / 9 : ℝ)) * pnBFactor η ξϕ := by
  rw [pnB_apply, pnBFactor, pn15Poly]; ring
private lemma pn15_ab_powers {η : ℝ} {f g : ℝ → ℝ}
    (hf : IsPN15 f 1 (197 * η / 72 - 2833 / 2016) (-(377 * Real.pi / 144)))
    (hg : IsPN15 g (-(3323 / 1824)) (-(3323 / 1824) * (19 * (576485 * η + 64718) / 5443074))
      ((3323 / 1824) * (1128011 * Real.pi / 478512))) :
    IsPN15 (fun x ↦ f x ^ 2) 1 (197 * η / 36 - 2833 / 1008) (-(377 * Real.pi / 72)) ∧
    IsPN15 (fun x ↦ f x ^ 4) 1 (197 * η / 18 - 2833 / 504) (-(377 * Real.pi / 36)) ∧
    IsPN15 (fun x ↦ f x ^ 2 * g x) (-(3323 / 1824)) (-(895361 * η / 65664) +
      112545631 / 23901696) (3633553 * Real.pi / 262656) :=
  have h2 := (isBigO_pn15_mul hf hf).congr_left fun _ ↦ by simp only [pn15Poly, sq]; ring
  ⟨h2, (isBigO_pn15_mul h2 h2).congr_left fun _ ↦ by simp only [pn15Poly]; ring,
    (isBigO_pn15_mul h2 hg).congr_left fun _ ↦ by simp only [pn15Poly]; ring⟩
private lemma rpow_neg_19_18 {ξ : ℝ} (hξ : 0 < ξ) :
    ξ ^ (-(19 / 18 : ℝ)) = (ξ ^ (19 / 18 : ℝ))⁻¹ := Real.rpow_neg hξ.le _
private lemma rpow_19_9 {ξ : ℝ} (hξ : 0 < ξ) : ξ ^ (19 / 9 : ℝ) = (ξ ^ (19 / 18 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ.le]; norm_num
private lemma rpow_38_9 {ξ : ℝ} (hξ : 0 < ξ) : ξ ^ (38 / 9 : ℝ) = (ξ ^ (19 / 18 : ℝ)) ^ 4 := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hξ.le]; norm_num
private lemma rpow_neg_19_9 {ξ : ℝ} (hξ : 0 < ξ) : ξ ^ (-(19 / 9 : ℝ)) =
    ((ξ ^ (19 / 18 : ℝ))⁻¹) ^ 2 := by rw [Real.rpow_neg hξ.le, inv_pow, rpow_19_9 hξ]
private lemma rpow_neg_38_9 {ξ : ℝ} (hξ : 0 < ξ) : ξ ^ (-(38 / 9 : ℝ)) =
    ((ξ ^ (19 / 18 : ℝ))⁻¹) ^ 4 := by rw [Real.rpow_neg hξ.le, inv_pow, rpow_38_9 hξ]
private noncomputable def nonSpinningM2Fac (η ξϕ : ℝ) : ℝ :=
  pn15Poly 23 (23 * (197 * η / 36 - 500615 / 23184)) (-(23 * (377 * Real.pi / 72))) ξϕ
private noncomputable def spinningM2Fac (η ξϕ : ℝ) : ℝ := pn15Poly (27 / 2)
  ((27 / 2) * (197 * η / 36 - 19073 / 1008)) (-((27 / 2) * (377 * Real.pi / 72))) ξϕ
private noncomputable def spinningJ2Fac (η ξϕ : ℝ) : ℝ := pn15Poly (15 / 2)
  ((15 / 2) * (197 * η / 36 - 82709 / 5040)) (-((15 / 2) * (377 * Real.pi / 72))) ξϕ
private lemma nonSpinningM2_eq (η A0 ξϕ : ℝ) : nonSpinningM2 η A0 ξϕ = nonSpinningM2Fac η ξϕ /
    (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) := by rw [nonSpinningM2_apply, nonSpinningM2Fac, pn15Poly]; ring
private lemma spinningM2_eq (η A0 ξϕ : ℝ) : spinningM2 η A0 ξϕ = spinningM2Fac η ξϕ /
    (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) := by rw [spinningM2_apply, spinningM2Fac, pn15Poly]; ring
private lemma spinningJ2_eq (η A0 ξϕ : ℝ) : spinningJ2 η A0 ξϕ = spinningJ2Fac η ξϕ /
    (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ)) := by rw [spinningJ2_apply, spinningJ2Fac, pn15Poly]; ring
private noncomputable def nonSpinningM4Py (η ξϕ : ℝ) : ℝ :=
  pn15Poly 180 (1970 * η - 65573 / 14) (-1885 * Real.pi) ξϕ
private noncomputable def nonSpinningM4Px (η ξϕ : ℝ) : ℝ := pn15Poly (-(76429 / 912))
  (21399813257 / 11950848 - 20593303 * η / 32832) (83571719 * Real.pi / 131328) ξϕ
private noncomputable def spinningM4Py (η ξϕ : ℝ) : ℝ :=
  pn15Poly (573 / 8) (37627 * η / 48 - 2277383 / 1344) (-(72007 * Real.pi / 96)) ξϕ
private noncomputable def spinningM4Px (η ξϕ : ℝ) : ℝ := pn15Poly (-(29907 / 608))
  (814097391 / 885248 - 895361 * η / 2432) (3633553 * Real.pi / 9728) ξϕ
private noncomputable def spinningJ4Py (η ξϕ : ℝ) : ℝ :=
  pn15Poly (105 / 4) (6895 * η / 24 - 54197 / 96) (-(13195 * Real.pi / 48)) ξϕ
private noncomputable def spinningJ4Px (η ξϕ : ℝ) : ℝ := pn15Poly (-(16615 / 608))
  (3523760411 / 7967232 - 4476805 * η / 21888) (18167765 * Real.pi / 87552) ξϕ
private lemma nonSpinningM4Paper_eq {η A0 A20 ξϕ : ℝ} (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 76429 * A0 ^ 2 - 164160 * A20 ≠ 0) (hξ : 0 < ξϕ) : nonSpinningM4Paper η A0 A20 ξϕ *
      ξϕ ^ (38 / 9 : ℝ) = nonSpinningM4Py η ξϕ / A0 ^ 4 + nonSpinningM4Px η ξϕ / (A0 ^ 2 * A20) :=
  by rw [nonSpinningM4Paper_apply, nonSpinningM4Py, nonSpinningM4Px, pn15Poly, pn15Poly]
     field_simp [hA0, hA20, hden, (Real.rpow_pos_of_pos hξ _).ne']; ring
private lemma spinningM4Paper_eq {η A0 A20 ξϕ : ℝ} (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 9969 * A0 ^ 2 - 14516 * A20 ≠ 0) (hξ : 0 < ξϕ) : spinningM4Paper η A0 A20 ξϕ *
      ξϕ ^ (38 / 9 : ℝ) = spinningM4Py η ξϕ / A0 ^ 4 + spinningM4Px η ξϕ / (A0 ^ 2 * A20) := by
  rw [spinningM4Paper_apply, spinningM4Py, spinningM4Px, pn15Poly, pn15Poly]
  field_simp [hA0, hA20, hden, (Real.rpow_pos_of_pos hξ _).ne']; ring
private lemma spinningJ4Paper_eq {η A0 A20 ξϕ : ℝ} (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 3323 * A0 ^ 2 - 3192 * A20 ≠ 0) (hξ : 0 < ξϕ) : spinningJ4Paper η A0 A20 ξϕ *
      ξϕ ^ (38 / 9 : ℝ) = spinningJ4Py η ξϕ / A0 ^ 4 + spinningJ4Px η ξϕ / (A0 ^ 2 * A20) := by
  have h5 : 5 / 9 - 16615 * A0 ^ 2 / (28728 * A20) = -(5 * (3323 * A0 ^ 2 - 3192 * A20)) /
      (28728 * A20) := by field_simp [hA20]; ring
  rw [spinningJ4Paper_apply, spinningJ4Py, spinningJ4Px, pn15Poly, pn15Poly, h5]
  set d := 3323 * A0 ^ 2 - 3192 * A20
  field_simp [hA0, hA20, hden, (Real.rpow_pos_of_pos hξ _).ne']; dsimp only [d]; ring
private abbrev M4FactorsBigO (η : ℝ) (Py Px M2Fac Q4 Q2 : ℝ → ℝ) : Prop :=
  ((fun ξϕ ↦ Py ξϕ - Q4 ξϕ * pnAFactor η ξϕ ^ 4) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧
  ((fun ξϕ ↦ Px ξϕ - 2 * Q2 ξϕ * (pnAFactor η ξϕ ^ 2 * pnBFactor η ξϕ)) =O[𝓝[>] 0]
    fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧
  ((fun ξϕ ↦ M2Fac ξϕ - Q2 ξϕ * pnAFactor η ξϕ ^ 2) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
private lemma m4_factors_helper {η q4₀ r₄ q2₀ r₂ : ℝ} {Py Px M2Fac Q4 Q2 : ℝ → ℝ}
    (hQ4 : ∀ ξϕ, Q4 ξϕ = q4₀ * (1 - r₄ * ξϕ ^ (2 / 3 : ℝ)))
    (hQ2 : ∀ ξϕ, Q2 ξϕ = q2₀ * (1 - r₂ * ξϕ ^ (2 / 3 : ℝ)))
    (hPy : ∀ ξϕ, Py ξϕ = pn15Poly q4₀ (-(q4₀ * r₄) + q4₀ * (197 * η / 18 - 2833 / 504))
      (-(q4₀ * (377 * Real.pi / 36))) ξϕ)
    (hPx : ∀ ξϕ, Px ξϕ = pn15Poly (2 * q2₀ * (-(3323 / 1824))) (2 * q2₀ * (-(895361 * η / 65664)
      + 112545631 / 23901696) + 2 * -(q2₀ * r₂) * (-(3323 / 1824)))
      (2 * q2₀ * (3633553 * Real.pi / 262656)) ξϕ)
    (hM2 : ∀ ξϕ, M2Fac ξϕ = pn15Poly q2₀ (-(q2₀ * r₂) + q2₀ * (197 * η / 36 - 2833 / 1008))
      (-(q2₀ * (377 * Real.pi / 72))) ξϕ) : M4FactorsBigO η Py Px M2Fac Q4 Q2 :=
  have ⟨ha2, ha4, hab⟩ := pn15_ab_powers (isBigO_pn15_of_eq (f := pnAFactor η) fun _ ↦ rfl)
    (isBigO_pn15_of_eq (f := pnBFactor η) fun _ ↦ rfl)
  ⟨(isBigO_pn15_mul (isPN15_Q hQ4) ha4).neg_left.congr_left fun ξϕ ↦ by
      rw [hPy]; simp only [pn15Poly]; ring,
   (isBigO_pn15_const_mul 2 (isBigO_pn15_mul (isPN15_Q hQ2) hab)).neg_left.congr_left fun ξϕ ↦ by
     rw [hPx]; simp only [pn15Poly]; ring,
   (isBigO_pn15_mul (isPN15_Q hQ2) ha2).neg_left.congr_left fun ξϕ ↦ by
     rw [hM2]; simp only [pn15Poly]; ring⟩
private lemma nonSpinning_m4_factors_isBigO (η : ℝ) : M4FactorsBigO η (nonSpinningM4Py η)
    (nonSpinningM4Px η) (nonSpinningM2Fac η) nonSpinningQ4 nonSpinningQ2 := by
  refine m4_factors_helper nonSpinningQ4_apply nonSpinningQ2_apply ?_ ?_ ?_ <;>
    exact fun _ ↦ by
      simp only [nonSpinningM4Py, nonSpinningM4Px, nonSpinningM2Fac, pn15Poly]; ring
private lemma spinningMass_m4_factors_isBigO (η : ℝ) : M4FactorsBigO η (spinningM4Py η)
    (spinningM4Px η) (spinningM2Fac η) spinningMassQ4 spinningMassQ2 := by
  refine m4_factors_helper spinningMassQ4_apply spinningMassQ2_apply ?_ ?_ ?_ <;>
    exact fun _ ↦ by simp only [spinningM4Py, spinningM4Px, spinningM2Fac, pn15Poly]; ring
private lemma spinningAngMom_m4_factors_isBigO (η : ℝ) : M4FactorsBigO η (spinningJ4Py η)
    (spinningJ4Px η) (spinningJ2Fac η) spinningAngMomQ4 spinningAngMomQ2 := by
  refine m4_factors_helper spinningAngMomQ4_apply spinningAngMomQ2_apply ?_ ?_ ?_ <;>
    exact fun _ ↦ by simp only [spinningJ4Py, spinningJ4Px, spinningJ2Fac, pn15Poly]; ring
private lemma m2_sub_Q2_helper {η A0 : ℝ} (hA0 : A0 ≠ 0) {M2 M2Fac Q2 : ℝ → ℝ}
    (hEq : ∀ ξϕ, M2 ξϕ = M2Fac ξϕ / (A0 ^ 2 * ξϕ ^ (19 / 9 : ℝ))) (hM2 : (fun ξϕ ↦ M2Fac ξϕ -
    Q2 ξϕ * pnAFactor η ξϕ ^ 2) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) : (fun ξϕ ↦ (M2 ξϕ - Q2 ξϕ *
    (pnA η ξϕ / A0) ^ 2) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (hM2.const_mul_left (1 / A0 ^ 2)).congr' (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
    dsimp only; rw [hEq ξϕ, pnA_eq_rpow_mul, rpow_neg_19_18 hξ, rpow_neg_19_9 hξ, rpow_19_9 hξ]
    field_simp [hA0, (Real.rpow_pos_of_pos hξ _).ne']) EventuallyEq.rfl

/-- 1.5PN agreement of `nonSpinningM2` with `Q₂ (pnA / A₀)^2` to relative `O(ξ_ϕ^{4/3})`. -/
theorem nonSpinningM2_sub_Q2_isBigO (η A0 : ℝ) (hA0 : A0 ≠ 0) : (fun ξϕ ↦ (nonSpinningM2 η A0 ξϕ -
    nonSpinningQ2 ξϕ * (pnA η ξϕ / A0) ^ 2) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦
    ξϕ ^ (4 / 3 : ℝ) :=
  m2_sub_Q2_helper hA0 (nonSpinningM2_eq η A0) (nonSpinning_m4_factors_isBigO η).2.2
/-- 1.5PN agreement of `spinningM2` with `Q_{χ2} (pnA / A₀)^2` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningM2_sub_Q2_isBigO (η A0 : ℝ) (hA0 : A0 ≠ 0) : (fun ξϕ ↦ (spinningM2 η A0 ξϕ -
    spinningMassQ2 ξϕ * (pnA η ξϕ / A0) ^ 2) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦
    ξϕ ^ (4 / 3 : ℝ) :=
  m2_sub_Q2_helper hA0 (spinningM2_eq η A0) (spinningMass_m4_factors_isBigO η).2.2
/-- 1.5PN agreement of `spinningJ2` with `J_{Q2} (pnA / A₀)^2` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningJ2_sub_Q2_isBigO (η A0 : ℝ) (hA0 : A0 ≠ 0) : (fun ξϕ ↦ (spinningJ2 η A0 ξϕ -
    spinningAngMomQ2 ξϕ * (pnA η ξϕ / A0) ^ 2) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦
    ξϕ ^ (4 / 3 : ℝ) :=
  m2_sub_Q2_helper hA0 (spinningJ2_eq η A0) (spinningAngMom_m4_factors_isBigO η).2.2

private lemma b0_zero_combine {M4P Py Px M2Fac Q4 Q2 : ℝ → ℝ} {η A0 A20 : ℝ}
    (hEq : ∀ ξϕ, 0 < ξϕ → M4P ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / A0 ^ 4 + Px ξϕ / (A0 ^ 2 * A20))
    (hF : M4FactorsBigO η Py Px M2Fac Q4 Q2) : (fun ξϕ ↦ (M4P ξϕ - (Q4 ξϕ * (pnA η ξϕ / A0) ^ 4 +
      2 * Q2 ξϕ * (pnA η ξϕ ^ 2 * pnB η ξϕ) / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ((hF.1.const_mul_left (1 / A0 ^ 4)).add (hF.2.1.const_mul_left (1 / (A0 ^ 2 * A20)))).congr'
    (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
      dsimp only; have ht : ξϕ ^ (19 / 18 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
      have hM' : M4P ξϕ = (Py ξϕ / A0 ^ 4 + Px ξϕ / (A0 ^ 2 * A20)) / (ξϕ ^ (19 / 18 : ℝ)) ^ 4 :=
        eq_div_of_mul_eq (pow_ne_zero 4 ht) (by rw [← rpow_38_9 hξ]; exact hEq ξϕ hξ)
      rw [hM', pnA_eq_rpow_mul, pnB_eq_rpow_mul, rpow_neg_19_18 hξ, rpow_neg_19_9 hξ,
        rpow_neg_38_9 hξ]; field_simp [ht]; ring) EventuallyEq.rfl

/-- `B₀ = 0` identity for Eq. (47): `nonSpinningM4Paper` equals the `B₀ = 0` expansion
`Q₄ (pnA / A₀)^4 + 2 Q₂ pnA^2 pnB / (A₀^2 A₂₀)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem nonSpinningM4Paper_sub_B0_zero_isBigO (η A0 A20 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 76429 * A0 ^ 2 - 164160 * A20 ≠ 0) : (fun ξϕ ↦ (nonSpinningM4Paper η A0 A20 ξϕ -
    (nonSpinningQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * nonSpinningQ2 ξϕ * (pnA η ξϕ ^ 2 * pnB η ξϕ) /
    (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  b0_zero_combine (fun _ ↦ nonSpinningM4Paper_eq hA0 hA20 hden) (nonSpinning_m4_factors_isBigO η)
/-- `B₀ = 0` identity for Eq. (48): `spinningM4Paper` equals the `B₀ = 0` expansion
`Q_{χ4} (pnA / A₀)^4 + 2 Q_{χ2} pnA^2 pnB / (A₀^2 A₂₀)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningM4Paper_sub_B0_zero_isBigO (η A0 A20 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 9969 * A0 ^ 2 - 14516 * A20 ≠ 0) : (fun ξϕ ↦ (spinningM4Paper η A0 A20 ξϕ -
    (spinningMassQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * spinningMassQ2 ξϕ * (pnA η ξϕ ^ 2 * pnB η ξϕ)
    / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  b0_zero_combine (fun _ ↦ spinningM4Paper_eq hA0 hA20 hden) (spinningMass_m4_factors_isBigO η)
/-- `B₀ = 0` identity for Eq. (49): `spinningJ4Paper` equals the `B₀ = 0` expansion
`J_{Q4} (pnA / A₀)^4 + 2 J_{Q2} pnA^2 pnB / (A₀^2 A₂₀)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningJ4Paper_sub_B0_zero_isBigO (η A0 A20 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 3323 * A0 ^ 2 - 3192 * A20 ≠ 0) : (fun ξϕ ↦ (spinningJ4Paper η A0 A20 ξϕ -
    (spinningAngMomQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * spinningAngMomQ2 ξϕ * (pnA η ξϕ ^ 2 *
    pnB η ξϕ) / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  b0_zero_combine (fun _ ↦ spinningJ4Paper_eq hA0 hA20 hden) (spinningAngMom_m4_factors_isBigO η)

private lemma m4_repaired_sub_helper {M4P M4_exact M2 M2_exact : ℝ → ℝ} (hP : (fun ξϕ ↦ (M4P ξϕ -
    M4_exact ξϕ) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) (h2 : (fun ξϕ ↦
    (M2 ξϕ - M2_exact ξϕ) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) (c : ℝ) :
    (fun ξϕ ↦ ((M4P ξϕ - c * M2 ξϕ) - (M4_exact ξϕ - c * M2_exact ξϕ)) / ξϕ ^ (-(38 / 9 : ℝ)))
      =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (hP.add (((h2.const_mul_left (-c)).mul (isBigO_rpow_le_rpow (by norm_num : (0 : ℝ) ≤
    19 / 9))).congr_right fun _ ↦ by rw [Real.rpow_zero, mul_one])).congr'
    (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
      dsimp only; rw [rpow_neg_19_9 hξ, rpow_neg_38_9 hξ, rpow_19_9 hξ]
      field_simp [(Real.rpow_pos_of_pos hξ _).ne']; ring) EventuallyEq.rfl

/-- Repaired 1.5PN agreement for `nonSpinningM4Repaired` with `B₀` restored. -/
theorem nonSpinningM4Repaired_sub_isBigO (η A0 A20 B0 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 76429 * A0 ^ 2 - 164160 * A20 ≠ 0) : (fun ξϕ ↦ (nonSpinningM4Repaired η A0 A20 B0 ξϕ
    - (nonSpinningQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * nonSpinningQ2 ξϕ * (pnA η ξϕ ^ 2 *
    (pnB η ξϕ - B0)) / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
    fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (m4_repaired_sub_helper (nonSpinningM4Paper_sub_B0_zero_isBigO η A0 A20 hA0 hA20 hden)
    (nonSpinningM2_sub_Q2_isBigO η A0 hA0) (2 * (B0 / A20))).congr_left fun _ ↦ by simp; ring
/-- Repaired 1.5PN agreement for `spinningM4Repaired` with `B₀` restored. -/
theorem spinningM4Repaired_sub_isBigO (η A0 A20 B0 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 9969 * A0 ^ 2 - 14516 * A20 ≠ 0) : (fun ξϕ ↦ (spinningM4Repaired η A0 A20 B0 ξϕ -
    (spinningMassQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * spinningMassQ2 ξϕ * (pnA η ξϕ ^ 2 *
    (pnB η ξϕ - B0)) / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
    fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (m4_repaired_sub_helper (spinningM4Paper_sub_B0_zero_isBigO η A0 A20 hA0 hA20 hden)
    (spinningM2_sub_Q2_isBigO η A0 hA0) (2 * (B0 / A20))).congr_left fun _ ↦ by simp; ring
/-- Repaired 1.5PN agreement for `spinningJ4Repaired` with `B₀` restored. -/
theorem spinningJ4Repaired_sub_isBigO (η A0 A20 B0 : ℝ) (hA0 : A0 ≠ 0) (hA20 : A20 ≠ 0)
    (hden : 3323 * A0 ^ 2 - 3192 * A20 ≠ 0) : (fun ξϕ ↦ (spinningJ4Repaired η A0 A20 B0 ξϕ -
    (spinningAngMomQ4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * spinningAngMomQ2 ξϕ * (pnA η ξϕ ^ 2 *
    (pnB η ξϕ - B0)) / (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
    fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (m4_repaired_sub_helper (spinningJ4Paper_sub_B0_zero_isBigO η A0 A20 hA0 hA20 hden)
    (spinningJ2_sub_Q2_isBigO η A0 hA0) (2 * (B0 / A20))).congr_left fun _ ↦ by simp; ring

/-! ## Initial-Eccentricity `O(e₀^6)` + `O(ξ_ϕ^{4/3})` Flux Expansion Theorems -/

private lemma isBigO_pow1 (p : ℕ) (hp : 1 ≤ p := by decide) :
    (fun t : ℝ ↦ t ^ p) =O[𝓝[>] 0] fun t ↦ t := by
  simpa using isBigO_rpow_le_rpow (Nat.cast_le.mpr hp)
private lemma comp_init_ecc_isBigO (y Φ : ℝ → ℝ) (c₁ c₃ Φ₀ Φ₂ Φ₄ : ℝ)
    (hy : (fun e₀ ↦ y e₀ - (c₁ * e₀ + c₃ * e₀ ^ 3)) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 5)
    (hΦ : (fun eₜ ↦ Φ eₜ - (Φ₀ + Φ₂ * eₜ ^ 2 + Φ₄ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6) :
    (fun e₀ ↦ Φ (y e₀) - (Φ₀ + e₀ ^ 2 * (Φ₂ * c₁ ^ 2) + e₀ ^ 4 * (Φ₄ * c₁ ^ 4 +
      2 * Φ₂ * c₁ * c₃))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  have hl : (fun e₀ : ℝ ↦ c₁ * e₀ + c₃ * e₀ ^ 3) =O[𝓝[>] 0] fun e₀ ↦ e₀ :=
    ((Asymptotics.isBigO_refl _ _).const_mul_left c₁).add ((isBigO_pow1 3).const_mul_left c₃)
  have he1 : y =O[𝓝[>] 0] fun e₀ ↦ e₀ :=
    ((hy.trans (isBigO_pow1 5)).add hl).congr_left fun _ ↦ by ring
  have hsq : (fun e₀ ↦ y e₀ ^ 2 - (c₁ ^ 2 * e₀ ^ 2 + 2 * c₁ * c₃ * e₀ ^ 4)) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 6 := ((((he1.add hl).mul hy).congr (fun _ ↦ by ring) (fun _ ↦ by ring) :
    (fun e₀ ↦ y e₀ ^ 2 - (c₁ * e₀ + c₃ * e₀ ^ 3) ^ 2) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6).add
    ((Asymptotics.isBigO_refl (fun e₀ : ℝ ↦ e₀ ^ 6) _).const_mul_left (c₃ ^ 2))).congr_left
    fun _ ↦ by ring
  have hsq2 : (fun e₀ ↦ y e₀ ^ 2 - c₁ ^ 2 * e₀ ^ 2) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 4 :=
    ((hsq.trans (by simpa using isBigO_rpow_le_rpow (by norm_num : (4 : ℝ) ≤ 6))).add
      ((Asymptotics.isBigO_refl (fun e₀ : ℝ ↦ e₀ ^ 4) _).const_mul_left (2 * c₁ * c₃))).congr_left
      fun _ ↦ by ring
  have hp4 : (fun e₀ ↦ y e₀ ^ 4 - c₁ ^ 4 * e₀ ^ 4) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
    (hsq2.mul ((he1.pow 2).add ((Asymptotics.isBigO_refl (fun e₀ : ℝ ↦ e₀ ^ 2) _).const_mul_left
      (c₁ ^ 2)))).congr (fun _ ↦ by ring) fun _ ↦ by ring
  (((hΦ.comp_tendsto (he1.trans_tendsto ((continuous_id.tendsto 0).mono_left
    nhdsWithin_le_nhds))).trans (he1.pow 6)).add (hsq.const_mul_left Φ₂) |>.add
    (hp4.const_mul_left Φ₄)).congr_left fun _ ↦ by dsimp only [Function.comp_def]; ring
private lemma init_ecc_flux_helper {a b ξ₀ ξϕ C Φ₀ Φ₂ Φ₄ : ℝ} (k : ℝ) (hξ₀ : ξ₀ ∈ Icc a b)
    (hξ : ξϕ ∈ Icc a b) {f₁ f₃ F₁ B Φ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
      ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤ C * |y e₀ s| ^ 5)
    (hΦ : (fun eₜ ↦ Φ eₜ - (Φ₀ + Φ₂ * eₜ ^ 2 + Φ₄ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6) :
    let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ k * Φ (y e₀ ξϕ) - k * (Φ₀ + e₀ ^ 2 * (Φ₂ * (A ξϕ / A ξ₀) ^ 2) + e₀ ^ 4 *
      (Φ₄ * (A ξϕ / A ξ₀) ^ 4 + 2 * Φ₂ * (A ξϕ ^ 2 * (B ξϕ - B ξ₀)) / (A ξ₀ ^ 2 * A₂₀))))
      =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  ((comp_init_ecc_isBigO (fun e₀ ↦ y e₀ ξϕ) Φ (eccFactorA F₁ ξϕ / eccFactorA F₁ ξ₀)
    (eccFactorA F₁ ξϕ * (B ξϕ - B ξ₀) / (eccFactorA F₁ ξ₀ * eccFactorA2 F₁ ξ₀)) Φ₀ Φ₂ Φ₄
    ((perturbed_ode_third_order_isBigO hξ₀ hξ hf₁ hf₃ hF₁ hB hy).congr_left fun _ ↦ by ring)
    hΦ).const_mul_left k).congr_left fun _ ↦ by ring

/-- `O(e₀^6)` initial-eccentricity expansion of `loNonSpinningAvgMassRate` along a solution
`y(e₀, ξ_ϕ)` of the perturbed eccentricity ODE. -/
theorem loNonSpinningAvgMassRate_init_ecc_isBigO {a b ξ₀ ξϕ C m₁ m₂ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    (hξ : ξϕ ∈ Icc a b) {f₁ f₃ F₁ B : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
      ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loNonSpinningAvgMassRate m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ) -
      (32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * M ^ 8)) * (nonSpinningEtCoeff0 η ξϕ + e₀ ^ 2 *
      (nonSpinningEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) + e₀ ^ 4 * (nonSpinningEtCoeff4 η ξϕ *
      (A ξϕ / A ξ₀) ^ 4 + 2 * nonSpinningEtCoeff2 η ξϕ * (A ξϕ ^ 2 * (B ξϕ - B ξ₀)) / (A ξ₀ ^ 2 *
      A₂₀)))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  (init_ecc_flux_helper (32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8)) hξ₀ hξ hf₁
    hf₃ hF₁ hB hy (nonSpinningProd_et_isBigO _ ξϕ)).congr_left fun _ ↦ by
    rw [loNonSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- `O(e₀^6)` initial-eccentricity expansion of `loSpinningAvgMassRate` along a solution
`y(e₀, ξ_ϕ)` of the perturbed eccentricity ODE. -/
theorem loSpinningAvgMassRate_init_ecc_isBigO {a b ξ₀ ξϕ C eps m₁ m₂ χ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    (hξ : ξϕ ∈ Icc a b) {f₁ f₃ F₁ B : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
      ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loSpinningAvgMassRate eps m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ)
      χ - (-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * M ^ 7))) *
      (spinningMassEtCoeff0 η ξϕ + e₀ ^ 2 * (spinningMassEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) +
      e₀ ^ 4 * (spinningMassEtCoeff4 η ξϕ * (A ξϕ / A ξ₀) ^ 4 + 2 * spinningMassEtCoeff2 η ξϕ *
      (A ξϕ ^ 2 * (B ξϕ - B ξ₀)) / (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  (init_ecc_flux_helper (-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 /
    (5 * totalMass m₁ m₂ ^ 7))) hξ₀ hξ hf₁ hf₃ hF₁ hB hy
    (spinningMassProd_et_isBigO _ ξϕ)).congr_left fun _ ↦ by
    rw [loSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- `O(e₀^6)` initial-eccentricity expansion of `loSpinningAvgAngMomRate` along a solution
`y(e₀, ξ_ϕ)` of the perturbed eccentricity ODE. -/
theorem loSpinningAvgAngMomRate_init_ecc_isBigO {a b ξ₀ ξϕ C m₁ m₂ χ : ℝ} (hξ₀ : ξ₀ ∈ Icc a b)
    (hξ : ξϕ ∈ Icc a b) {f₁ f₃ F₁ B : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hF₁ : ∀ s ∈ Icc a b, HasDerivAt F₁ (f₁ s) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * F₁ s) * f₃ s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
      ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * f₁ s + y e₀ s ^ 3 * f₃ s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loSpinningAvgAngMomRate m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ) χ
      - (-(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * M ^ 6))) *
      (spinningAngMomEtCoeff0 η ξϕ + e₀ ^ 2 * (spinningAngMomEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) +
      e₀ ^ 4 * (spinningAngMomEtCoeff4 η ξϕ * (A ξϕ / A ξ₀) ^ 4 + 2 * spinningAngMomEtCoeff2 η ξϕ
      * (A ξϕ ^ 2 * (B ξϕ - B ξ₀)) / (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  (init_ecc_flux_helper (-(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 /
    (5 * totalMass m₁ m₂ ^ 6))) hξ₀ hξ hf₁ hf₃ hF₁ hB hy
    (spinningAngMomProd_et_isBigO _ ξϕ)).congr_left fun _ ↦ by
    rw [loSpinningAvgAngMomRate_apply, radialFreqOfAzimuthal_apply]; ring

private lemma pn_init_ecc_flux_helper {a b ξ₀ ξϕ C η Φ₀ Φ₂ Φ₄ : ℝ} (k : ℝ) (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξϕ ∈ Icc a b) {B : ℝ → ℝ} (hB : ∀ s ∈ Icc a b,
      HasDerivAt B (Real.exp (2 * pnF1AntiDeriv η s) * pnF3 η s) s) {y : ℝ → ℝ → ℝ}
    (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧ y e₀ ξ₀ = e₀ ∧
      ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * pnF1 η s + y e₀ s ^ 3 * pnF3 η s)| ≤
        C * |y e₀ s| ^ 5) {Φ : ℝ → ℝ}
    (hΦ : (fun eₜ ↦ Φ eₜ - (Φ₀ + Φ₂ * eₜ ^ 2 + Φ₄ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6) :
    let F₁ := pnF1AntiDeriv η; let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ k * Φ (y e₀ ξϕ) - k * (Φ₀ + e₀ ^ 2 * (Φ₂ * (A ξϕ / A ξ₀) ^ 2) + e₀ ^ 4 * (Φ₄ *
      (A ξϕ / A ξ₀) ^ 4 + 2 * Φ₂ * (A ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) /
      (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 := by
  have hne : ∀ x ∈ Icc a b, x ≠ 0 := fun _ hx ↦ (ha.trans_le hx.1).ne'
  have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (-(1 / 3 : ℝ))) (Icc a b) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (hne x hx)
  have hf3 : ContinuousOn (pnF3 η) (Icc a b) := (((continuousOn_const.div continuousOn_id
    hne).add (continuousOn_const.mul hrp)).add continuousOn_const).congr fun _ _ ↦ pnF3_apply η _
  have hF1 : ∀ s ∈ Icc a b, HasDerivAt (pnF1AntiDeriv η) (pnF1 η s) s :=
    fun _ hs ↦ hasDerivAt_pnF1AntiDeriv η (ha.trans_le hs.1)
  dsimp only
  rw [← antideriv_sub_eq_eccFactorBSub hξ₀ hξ
    (fun _ hs ↦ (hF1 _ hs).continuousAt.continuousWithinAt) hf3 hB]
  exact init_ecc_flux_helper k hξ₀ hξ ((((continuousOn_const.div continuousOn_id hne).add
    (continuousOn_const.mul hrp)).sub continuousOn_const).congr fun _ _ ↦ pnF1_apply η _)
    hf3 hF1 hB hy hΦ

/-- Exact `O(e₀^6)` expansion specialized to the 1.5PN ODE `(pnF1, pnF3)` using
`eccFactorBSub`. -/
theorem loNonSpinningAvgMassRate_pn_init_ecc_isBigO {a b ξ₀ ξϕ C m₁ m₂ : ℝ} (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξϕ ∈ Icc a b) {B : ℝ → ℝ} (hB : ∀ s ∈ Icc a b, HasDerivAt B
      (Real.exp (2 * pnF1AntiDeriv (symMassRatio m₁ m₂) s) * pnF3 (symMassRatio m₁ m₂) s) s)
    {y : ℝ → ℝ → ℝ} (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧
      y e₀ ξ₀ = e₀ ∧ ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * pnF1 (symMassRatio m₁ m₂) s +
      y e₀ s ^ 3 * pnF3 (symMassRatio m₁ m₂) s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let F₁ := pnF1AntiDeriv η; let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loNonSpinningAvgMassRate m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ) -
      (32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * M ^ 8)) * (nonSpinningEtCoeff0 η ξϕ + e₀ ^ 2 *
      (nonSpinningEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) + e₀ ^ 4 * (nonSpinningEtCoeff4 η ξϕ *
      (A ξϕ / A ξ₀) ^ 4 + 2 * nonSpinningEtCoeff2 η ξϕ * (A ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀
      ξϕ) / (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0] fun e₀ ↦ e₀ ^ 6 :=
  (pn_init_ecc_flux_helper (32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * totalMass m₁ m₂ ^ 8)) ha hξ₀ hξ
    hB hy (nonSpinningProd_et_isBigO _ ξϕ)).congr_left fun _ ↦ by
    rw [loNonSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- Exact `O(e₀^6)` spinning mass expansion specialized to the 1.5PN ODE `(pnF1, pnF3)`. -/
theorem loSpinningAvgMassRate_pn_init_ecc_isBigO {a b ξ₀ ξϕ C eps m₁ m₂ χ : ℝ} (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξϕ ∈ Icc a b) {B : ℝ → ℝ} (hB : ∀ s ∈ Icc a b, HasDerivAt B
      (Real.exp (2 * pnF1AntiDeriv (symMassRatio m₁ m₂) s) * pnF3 (symMassRatio m₁ m₂) s) s)
    {y : ℝ → ℝ → ℝ} (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧
      y e₀ ξ₀ = e₀ ∧ ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * pnF1 (symMassRatio m₁ m₂) s +
      y e₀ s ^ 3 * pnF3 (symMassRatio m₁ m₂) s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let F₁ := pnF1AntiDeriv η; let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loSpinningAvgMassRate eps m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ)
      χ - (-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * M ^ 7))) *
      (spinningMassEtCoeff0 η ξϕ + e₀ ^ 2 * (spinningMassEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) +
      e₀ ^ 4 * (spinningMassEtCoeff4 η ξϕ * (A ξϕ / A ξ₀) ^ 4 + 2 * spinningMassEtCoeff2 η ξϕ *
      (A ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) / (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 6 :=
  (pn_init_ecc_flux_helper (-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 /
    (5 * totalMass m₁ m₂ ^ 7))) ha hξ₀ hξ hB hy (spinningMassProd_et_isBigO _ ξϕ)).congr_left
    fun _ ↦ by rw [loSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- Exact `O(e₀^6)` angular momentum expansion specialized to the 1.5PN ODE `(pnF1, pnF3)`. -/
theorem loSpinningAvgAngMomRate_pn_init_ecc_isBigO {a b ξ₀ ξϕ C m₁ m₂ χ : ℝ} (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξϕ ∈ Icc a b) {B : ℝ → ℝ} (hB : ∀ s ∈ Icc a b, HasDerivAt B
      (Real.exp (2 * pnF1AntiDeriv (symMassRatio m₁ m₂) s) * pnF3 (symMassRatio m₁ m₂) s) s)
    {y : ℝ → ℝ → ℝ} (hy : ∀ᶠ e₀ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b, DifferentiableAt ℝ (y e₀) s) ∧
      y e₀ ξ₀ = e₀ ∧ ∀ s ∈ Icc a b, |deriv (y e₀) s - (y e₀ s * pnF1 (symMassRatio m₁ m₂) s +
      y e₀ s ^ 3 * pnF3 (symMassRatio m₁ m₂) s)| ≤ C * |y e₀ s| ^ 5) :
    let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
    let F₁ := pnF1AntiDeriv η; let A := eccFactorA F₁; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun e₀ ↦ loSpinningAvgAngMomRate m₁ m₂ M (y e₀ ξϕ) (radialFreqOfAzimuthal η (y e₀ ξϕ) ξϕ) χ
      - (-(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * M ^ 6))) *
      (spinningAngMomEtCoeff0 η ξϕ + e₀ ^ 2 * (spinningAngMomEtCoeff2 η ξϕ * (A ξϕ / A ξ₀) ^ 2) +
      e₀ ^ 4 * (spinningAngMomEtCoeff4 η ξϕ * (A ξϕ / A ξ₀) ^ 4 + 2 * spinningAngMomEtCoeff2 η ξϕ
      * (A ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) / (A ξ₀ ^ 2 * A₂₀)))) =O[𝓝[>] 0]
      fun e₀ ↦ e₀ ^ 6 :=
  (pn_init_ecc_flux_helper (-(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 /
    (5 * totalMass m₁ m₂ ^ 6))) ha hξ₀ hξ hB hy (spinningAngMomProd_et_isBigO _ ξϕ)).congr_left
    fun _ ↦ by rw [loSpinningAvgAngMomRate_apply, radialFreqOfAzimuthal_apply]; ring

private lemma pn_scale_diff {C Q f g : ℝ → ℝ} {a₀ a₂ b₀ b₂ b₃ : ℝ} (hC : IsPN15 C a₀ a₂ 0)
    (hQ : IsPN15 Q a₀ a₂ 0) (hf : IsPN15 f b₀ b₂ b₃) (hg : IsPN15 g b₀ b₂ b₃) :
    (fun ξϕ ↦ C ξϕ * f ξϕ - Q ξϕ * g ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ((isBigO_pn15_mul hC hf).sub (isBigO_pn15_mul hQ hg)).congr_left fun _ ↦ by ring
private lemma pn_ode_coeffs_helper {η ξ₀ q4₀ r₄ q2₀ r₂ c₁ c₂ : ℝ} (hξ₀ : 0 < ξ₀)
    (hc : c₁ - c₂ ≠ 0) {C2 C4 Q2 Q4 : ℝ → ℝ} {M2 : ℝ → ℝ → ℝ → ℝ}
    {M4R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hC2 : (fun ξϕ ↦ C2 ξϕ - Q2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦
      ξϕ ^ (4 / 3 : ℝ)) (hC4 : (fun ξϕ ↦ C4 ξϕ - Q4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hQ4 : ∀ ξϕ, Q4 ξϕ = q4₀ * (1 - r₄ * ξϕ ^ (2 / 3 : ℝ))) (hQ2 : ∀ ξϕ, Q2 ξϕ = q2₀ * (1 -
      r₂ * ξϕ ^ (2 / 3 : ℝ))) (hM2 : ∀ A0, A0 ≠ 0 → (fun ξϕ ↦ (M2 η A0 ξϕ - Q2 ξϕ *
      (pnA η ξϕ / A0) ^ 2) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hM4R : ∀ A0 A20 B0, A0 ≠ 0 → A20 ≠ 0 → c₁ * A0 ^ 2 - c₂ * A20 ≠ 0 → (fun ξϕ ↦ (M4R η A0
      A20 B0 ξϕ - (Q4 ξϕ * (pnA η ξϕ / A0) ^ 4 + 2 * Q2 ξϕ * (pnA η ξϕ ^ 2 * (pnB η ξϕ - B0)) /
      (A0 ^ 2 * A20))) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    let F₁ := pnF1AntiDeriv η; let A₀ := eccFactorA F₁ ξ₀; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun ξϕ ↦ (C2 ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 2 - M2 η A₀ ξϕ) / ξϕ ^ (-(19 / 9 : ℝ)))
      =O[𝓝[>] 0] (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧ (fun ξϕ ↦ ((C4 ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 4 +
      2 * C2 ξϕ * (eccFactorA F₁ ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) / (A₀ ^ 2 * A₂₀)) -
      M4R η A₀ A₂₀ (pnB η ξ₀) ξϕ) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  intro F₁ A₀ A₂₀
  let aS := fun ξϕ ↦ eccFactorA F₁ ξϕ / ξϕ ^ (-(19 / 18 : ℝ))
  let bS := fun ξϕ ↦ eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ / ξϕ ^ (-(19 / 9 : ℝ))
  have hA0 := eccFactorA_ne_zero F₁ ξ₀; have hA20 := eccFactorA2_ne_zero F₁ ξ₀
  have hden : c₁ * A₀ ^ 2 - c₂ * A₂₀ ≠ 0 := (show c₁ * A₀ ^ 2 - c₂ * A₂₀ = (c₁ - c₂) * A₀ ^ 2 by
    dsimp only [A₀, A₂₀]; rw [eccFactorA2_eq_sq]; ring) ▸ mul_ne_zero hc (pow_ne_zero 2 hA0)
  have hQ4' := isPN15_Q hQ4; have hQ2' := isPN15_Q hQ2
  have ⟨ha2p, ha4p, habp⟩ := pn15_ab_powers (isBigO_pn15_of_eq (f := pnAFactor η) fun _ ↦ rfl)
    (isBigO_pn15_of_eq (f := pnBFactor η) fun _ ↦ rfl)
  have ⟨ha2, ha4, hab⟩ := pn15_ab_powers (η := η) (f := aS) (g := bS)
    ((eccFactorA_pnF1AntiDeriv_isBigO η).congr' (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦
      by dsimp only [aS]; rw [pnA_eq_rpow_mul, sub_div, mul_div_cancel_left₀ _
           (Real.rpow_pos_of_pos hξ _).ne', pnAFactor, pn15Poly]) EventuallyEq.rfl)
    (((pnB_sub_eccFactorBSub_isBigO η hξ₀).neg_left.add ((isBigO_rpow_le_rpow
      (by norm_num : (4 / 3 : ℝ) ≤ 19 / 9)).const_mul_left (pnB η ξ₀)).neg_left).congr'
      (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
        dsimp only [bS]; rw [pnB_eq_rpow_mul, rpow_neg_19_9 hξ, rpow_19_9 hξ, pnBFactor, pn15Poly]
        field_simp [(Real.rpow_pos_of_pos hξ _).ne']; ring) EventuallyEq.rfl)
  have hC2' : IsPN15 C2 q2₀ (-(q2₀ * r₂)) 0 := (hC2.add hQ2').congr_left fun _ ↦ by ring
  have hRem := (t_mul_O (tendsto_pn15 hQ2') (t_mul_O (tendsto_pn15 ha2p) (isBigO_rpow_le_rpow
    (by norm_num : (4 / 3 : ℝ) ≤ 19 / 9)))).const_mul_left (2 * pnB η ξ₀ / (A₀ ^ 2 * A₂₀))
  refine ⟨((pn_scale_diff hC2' hQ2' ha2 ha2p).const_mul_left (1 / A₀ ^ 2) |>.sub
      (hM2 A₀ hA0)).congr' (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
      dsimp only [aS]; rw [pnA_eq_rpow_mul, rpow_neg_19_18 hξ, rpow_neg_19_9 hξ]
      field_simp [hA0, (Real.rpow_pos_of_pos hξ _).ne']; ring) EventuallyEq.rfl,
    ((((pn_scale_diff ((hC4.add hQ4').congr_left fun _ ↦ by ring) hQ4' ha4 ha4p).const_mul_left
      (1 / A₀ ^ 4)).add (((pn_scale_diff hC2' hQ2' hab habp).const_mul_left
      (2 / (A₀ ^ 2 * A₂₀))).add hRem)).sub (hM4R A₀ A₂₀ (pnB η ξ₀) hA0 hA20 hden)).congr'
      (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
        dsimp only [aS, bS]; rw [pnA_eq_rpow_mul η ξϕ, pnB_eq_rpow_mul η ξϕ, rpow_neg_19_18 hξ,
          rpow_neg_19_9 hξ, rpow_neg_38_9 hξ, rpow_19_9 hξ]
        field_simp [hA0, hA20, (Real.rpow_pos_of_pos hξ _).ne']; ring) EventuallyEq.rfl⟩

/-- 1.5PN consistency between the non-spinning ODE coefficients `(e₀^0, e₀^2, e₀^4)` and
`(nonSpinningM0, nonSpinningM2, nonSpinningM4Repaired)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem nonSpinning_pn_ode_coeffs_sub_repaired_isBigO (η ξ₀ : ℝ) (hξ₀ : 0 < ξ₀) :
    let F₁ := pnF1AntiDeriv η; let A₀ := eccFactorA F₁ ξ₀; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun ξϕ ↦ nonSpinningEtCoeff0 η ξϕ - nonSpinningM0 ξϕ) =O[𝓝[>] 0]
      (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧
    (fun ξϕ ↦ (nonSpinningEtCoeff2 η ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 2 -
      nonSpinningM2 η A₀ ξϕ) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧
    (fun ξϕ ↦ ((nonSpinningEtCoeff4 η ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 4 + 2 *
      nonSpinningEtCoeff2 η ξϕ * (eccFactorA F₁ ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) /
      (A₀ ^ 2 * A₂₀)) - nonSpinningM4Repaired η A₀ A₂₀ (pnB η ξ₀) ξϕ) /
      ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ⟨nonSpinningM0_eq_Q0.symm ▸ nonSpinningEtCoeff0_sub_Q0_isBigO η,
    pn_ode_coeffs_helper (c₁ := 76429) (c₂ := 164160) hξ₀
    (by norm_num) (nonSpinningEtCoeff2_sub_Q2_isBigO η) (nonSpinningEtCoeff4_sub_Q4_isBigO η)
    nonSpinningQ4_apply nonSpinningQ2_apply (nonSpinningM2_sub_Q2_isBigO η)
    (nonSpinningM4Repaired_sub_isBigO η)⟩
/-- 1.5PN consistency between the spinning-mass ODE coefficients `(e₀^0, e₀^2, e₀^4)` and
`(spinningM0, spinningM2, spinningM4Repaired)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningMass_pn_ode_coeffs_sub_repaired_isBigO (η ξ₀ : ℝ) (hξ₀ : 0 < ξ₀) :
    let F₁ := pnF1AntiDeriv η; let A₀ := eccFactorA F₁ ξ₀; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun ξϕ ↦ spinningMassEtCoeff0 η ξϕ - spinningM0 ξϕ) =O[𝓝[>] 0] (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧
    (fun ξϕ ↦ (spinningMassEtCoeff2 η ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 2 - spinningM2 η A₀ ξϕ) /
      ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧ (fun ξϕ ↦
      ((spinningMassEtCoeff4 η ξϕ * (eccFactorA F₁ ξϕ / A₀) ^ 4 + 2 * spinningMassEtCoeff2 η ξϕ *
      (eccFactorA F₁ ξϕ ^ 2 * eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) / (A₀ ^ 2 * A₂₀)) -
      spinningM4Repaired η A₀ A₂₀ (pnB η ξ₀) ξϕ) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ⟨spinningM0_eq_Q0.symm ▸ spinningMassEtCoeff0_sub_Q0_isBigO η,
    pn_ode_coeffs_helper (c₁ := 9969) (c₂ := 14516) hξ₀
    (by norm_num) (spinningMassEtCoeff2_sub_Q2_isBigO η) (spinningMassEtCoeff4_sub_Q4_isBigO η)
    spinningMassQ4_apply spinningMassQ2_apply (spinningM2_sub_Q2_isBigO η)
    (spinningM4Repaired_sub_isBigO η)⟩
/-- 1.5PN consistency between the angular-momentum ODE coefficients `(e₀^0, e₀^2, e₀^4)` and
`(spinningJ0, spinningJ2, spinningJ4Repaired)` to relative `O(ξ_ϕ^{4/3})`. -/
theorem spinningAngMom_pn_ode_coeffs_sub_repaired_isBigO (η ξ₀ : ℝ) (hξ₀ : 0 < ξ₀) :
    let F₁ := pnF1AntiDeriv η; let A₀ := eccFactorA F₁ ξ₀; let A₂₀ := eccFactorA2 F₁ ξ₀
    (fun ξϕ ↦ spinningAngMomEtCoeff0 η ξϕ - spinningJ0 ξϕ) =O[𝓝[>] 0]
      (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧ (fun ξϕ ↦ (spinningAngMomEtCoeff2 η ξϕ *
      (eccFactorA F₁ ξϕ / A₀) ^ 2 - spinningJ2 η A₀ ξϕ) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0]
      (fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) ∧ (fun ξϕ ↦ ((spinningAngMomEtCoeff4 η ξϕ *
      (eccFactorA F₁ ξϕ / A₀) ^ 4 + 2 * spinningAngMomEtCoeff2 η ξϕ * (eccFactorA F₁ ξϕ ^ 2 *
      eccFactorBSub F₁ (pnF3 η) ξ₀ ξϕ) / (A₀ ^ 2 * A₂₀)) - spinningJ4Repaired η A₀ A₂₀ (pnB η ξ₀)
      ξϕ) / ξϕ ^ (-(38 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ⟨spinningJ0_eq_Q0.symm ▸ spinningAngMomEtCoeff0_sub_Q0_isBigO η,
    pn_ode_coeffs_helper (c₁ := 3323) (c₂ := 3192) hξ₀
    (by norm_num) (spinningAngMomEtCoeff2_sub_Q2_isBigO η)
    (spinningAngMomEtCoeff4_sub_Q4_isBigO η) spinningAngMomQ4_apply spinningAngMomQ2_apply
    (spinningJ2_sub_Q2_isBigO η) (spinningJ4Repaired_sub_isBigO η)⟩

/-! ## Erratum Theorems for Omitted `-B(ξ_{ϕ,0})` (Eqs. 47–49) and Non-Vacuity -/

private lemma tendsto_pnAF (η) : Tendsto (pnAFactor η) (𝓝[>] 0) (𝓝 1) := tendsto_pn15Poly _ _ _
private lemma tendsto_pnA2F (η) : Tendsto (pnA2Factor η) (𝓝[>] 0) (𝓝 1) := tendsto_pn15Poly _ _ _
private lemma m4Paper_pn_eq {η ξ₀ ξϕ : ℝ} (hξ₀ : 0 < ξ₀) (hξ : 0 < ξϕ) {M4P : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Py Px : ℝ → ℝ} (hEq : M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ /
      pnA η ξ₀ ^ 4 + Px ξϕ / (pnA η ξ₀ ^ 2 * pnA2 η ξ₀)) (haf : pnAFactor η ξ₀ ≠ 0)
    (ha2f : pnA2Factor η ξ₀ ≠ 0) : M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξϕ = (ξ₀ / ξϕ) ^ (38 / 9 : ℝ) *
      (Py ξϕ * pnA2Factor η ξ₀ + Px ξϕ * pnAFactor η ξ₀ ^ 2) /
      (pnAFactor η ξ₀ ^ 4 * pnA2Factor η ξ₀) := by
  rw [eq_div_of_mul_eq (Real.rpow_pos_of_pos hξ _).ne' hEq, pnA_eq_rpow_mul, pnA2_eq_rpow_mul,
    rpow_neg_19_18 hξ₀, rpow_neg_19_9 hξ₀, Real.div_rpow hξ₀.le hξ.le, rpow_38_9 hξ₀,
    rpow_38_9 hξ]
  field_simp [(Real.rpow_pos_of_pos hξ₀ _).ne', (Real.rpow_pos_of_pos hξ _).ne', haf, ha2f]
private lemma m4Repaired_pn_eq {η ξ₀ ξϕ : ℝ} (hξ₀ : 0 < ξ₀) (hξ : 0 < ξϕ)
    {M4P : ℝ → ℝ → ℝ → ℝ → ℝ} {M2 : ℝ → ℝ → ℝ → ℝ} {Py Px M2Fac : ℝ → ℝ} (hEq : M4P η (pnA η ξ₀)
      (pnA2 η ξ₀) ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / pnA η ξ₀ ^ 4 + Px ξϕ / (pnA η ξ₀ ^ 2 *
      pnA2 η ξ₀)) (hM2 : M2 η (pnA η ξ₀) ξϕ = M2Fac ξϕ / (pnA η ξ₀ ^ 2 * ξϕ ^ (19 / 9 : ℝ)))
    (haf : pnAFactor η ξ₀ ≠ 0) (ha2f : pnA2Factor η ξ₀ ≠ 0) : M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξϕ -
      2 * (pnB η ξ₀ / pnA2 η ξ₀) * M2 η (pnA η ξ₀) ξϕ = (ξ₀ / ξϕ) ^ (19 / 9 : ℝ) / (pnAFactor η
      ξ₀ ^ 4 * pnA2Factor η ξ₀) * ((ξ₀ / ξϕ) ^ (19 / 9 : ℝ) * (Py ξϕ * pnA2Factor η ξ₀ + Px ξϕ *
      pnAFactor η ξ₀ ^ 2) - 2 * pnBFactor η ξ₀ * M2Fac ξϕ * pnAFactor η ξ₀ ^ 2) := by
  rw [m4Paper_pn_eq hξ₀ hξ hEq haf ha2f, hM2, pnA_eq_rpow_mul, pnA2_eq_rpow_mul, pnB_eq_rpow_mul,
    rpow_neg_19_18 hξ₀, rpow_neg_19_9 hξ₀, Real.div_rpow hξ₀.le hξ.le, Real.div_rpow hξ₀.le hξ.le,
    rpow_19_9 hξ₀, rpow_19_9 hξ, rpow_38_9 hξ₀, rpow_38_9 hξ]
  field_simp [(Real.rpow_pos_of_pos hξ₀ _).ne', (Real.rpow_pos_of_pos hξ _).ne', haf, ha2f]
private lemma lin_pn_ne_zero {η ξ₀ a b : ℝ} (hξ₀ : 0 < ξ₀) (h : a * pnAFactor η ξ₀ ^ 2 - b *
    pnA2Factor η ξ₀ ≠ 0) : a * pnA η ξ₀ ^ 2 - b * pnA2 η ξ₀ ≠ 0 := by
  have heq : a * pnA η ξ₀ ^ 2 - b * pnA2 η ξ₀ = ((ξ₀ ^ (19 / 18 : ℝ))⁻¹) ^ 2 * (a * pnAFactor η
      ξ₀ ^ 2 - b * pnA2Factor η ξ₀) := by
    rw [pnA_eq_rpow_mul, pnA2_eq_rpow_mul, rpow_neg_19_18 hξ₀, rpow_neg_19_9 hξ₀]; ring
  exact heq ▸ mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Real.rpow_pos_of_pos hξ₀ _).ne')) h
private lemma pn_diag_eq_of {η a b : ℝ} (hab : a - b ≠ 0) {M4P : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Py Px : ℝ → ℝ} (hEq : ∀ {A0 A20 ξϕ}, A0 ≠ 0 → A20 ≠ 0 → a * A0 ^ 2 - b * A20 ≠ 0 →
      0 < ξϕ → M4P η A0 A20 ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / A0 ^ 4 + Px ξϕ / (A0 ^ 2 * A20)) :
    ∀ᶠ ξ₀ in 𝓝[>] 0, 0 < ξ₀ ∧ pnAFactor η ξ₀ ≠ 0 ∧ pnA2Factor η ξ₀ ≠ 0 ∧ M4P η (pnA η ξ₀)
      (pnA2 η ξ₀) ξ₀ * ξ₀ ^ (38 / 9 : ℝ) = Py ξ₀ / pnA η ξ₀ ^ 4 + Px ξ₀ / (pnA η ξ₀ ^ 2 *
      pnA2 η ξ₀) := by
  have ht : Tendsto (fun ξ₀ ↦ a * pnAFactor η ξ₀ ^ 2 - b * pnA2Factor η ξ₀) (𝓝[>] 0)
      (𝓝 (a - b)) := by
    simpa using (((tendsto_pnAF η).pow 2).const_mul a).sub ((tendsto_pnA2F η).const_mul b)
  filter_upwards [self_mem_nhdsWithin, (tendsto_pnAF η).eventually_ne one_ne_zero,
    (tendsto_pnA2F η).eventually_ne one_ne_zero, pnA_ne_zero_eventually η,
    pnA2_ne_zero_eventually η, ht.eventually_ne hab] with ξ₀ hξ h1 h2 ha ha2 hd
  exact ⟨hξ, h1, h2, hEq ha ha2 (lin_pn_ne_zero hξ hd) hξ⟩
private lemma tendsto_diag_paper_of {η a b cPy py2 py3 cPx px2 px3 cLim : ℝ} (hab : a - b ≠ 0)
    {M4P : ℝ → ℝ → ℝ → ℝ → ℝ} {Py Px : ℝ → ℝ} (hEq : ∀ {A0 A20 ξϕ}, A0 ≠ 0 → A20 ≠ 0 →
      a * A0 ^ 2 - b * A20 ≠ 0 → 0 < ξϕ → M4P η A0 A20 ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / A0 ^ 4 +
      Px ξϕ / (A0 ^ 2 * A20)) (hc : cPy + cPx = cLim) (hPy : ∀ ξϕ, Py ξϕ = pn15Poly cPy py2 py3
      ξϕ) (hPx : ∀ ξϕ, Px ξϕ = pn15Poly cPx px2 px3 ξϕ) :
    Tendsto (fun ξ₀ ↦ M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 cLim) := by
  have ht := (((tendsto_pn15Poly cPy py2 py3).mul (tendsto_pnA2F η)).add ((tendsto_pn15Poly cPx
    px2 px3).mul ((tendsto_pnAF η).pow 2))).div (((tendsto_pnAF η).pow 4).mul (tendsto_pnA2F η))
    (by norm_num)
  rw [show (cPy * 1 + cPx * 1 ^ 2) / (1 ^ 4 * 1) = cLim by simp [hc]] at ht
  exact ht.congr' ((pn_diag_eq_of hab hEq).mono fun ξ₀ ⟨hξ, h1, h2, hE⟩ ↦ by
    simp only [Pi.div_apply]; rw [m4Paper_pn_eq hξ hξ hE h1 h2, div_self hξ.ne', Real.one_rpow,
      one_mul, hPy, hPx])

/-- Erratum theorem (boundary limit along `ξ_ϕ = ξ₀ → 0⁺`): evaluating verbatim Eqs. (47)–(49)
at `ξ_ϕ = ξ₀` with `(A₀, A₂₀) = (pnA η ξ₀, pnA2 η ξ₀)` yields wrong 0PN limits `87731/912`,
`13641/608`, and `-655/608 < 0` (opposite sign to `+105/4`). -/
theorem tendsto_diagonal_M4Paper_errata (η : ℝ) :
    Tendsto (fun ξ₀ ↦ nonSpinningM4Paper η (pnA η ξ₀) (pnA2 η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 (87731 / 912))
      ∧ Tendsto (fun ξ₀ ↦ spinningM4Paper η (pnA η ξ₀) (pnA2 η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 (13641 / 608))
      ∧ Tendsto (fun ξ₀ ↦ spinningJ4Paper η (pnA η ξ₀) (pnA2 η ξ₀) ξ₀) (𝓝[>] 0)
        (𝓝 (-(655 / 608))) :=
  ⟨tendsto_diag_paper_of (by norm_num) nonSpinningM4Paper_eq (by norm_num) (fun _ ↦ rfl)
    (fun _ ↦ rfl), tendsto_diag_paper_of (by norm_num) spinningM4Paper_eq (by norm_num)
    (fun _ ↦ rfl) (fun _ ↦ rfl), tendsto_diag_paper_of (by norm_num) spinningJ4Paper_eq
    (by norm_num) (fun _ ↦ rfl) fun _ ↦ rfl⟩

private lemma tendsto_scaled_paper_helper {η A0 a b cPy py2 py3 cPx px2 px3 cLim : ℝ}
    (hA0 : A0 ≠ 0) (hab : a - b ≠ 0) {M4P : ℝ → ℝ → ℝ → ℝ → ℝ} {Py Px : ℝ → ℝ}
    (hEq : ∀ {A0 A20 ξϕ}, A0 ≠ 0 → A20 ≠ 0 → a * A0 ^ 2 - b * A20 ≠ 0 → 0 < ξϕ →
      M4P η A0 A20 ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / A0 ^ 4 + Px ξϕ / (A0 ^ 2 * A20))
    (hc : cPy + cPx = cLim) (hPy : ∀ ξϕ, Py ξϕ = pn15Poly cPy py2 py3 ξϕ)
    (hPx : ∀ ξϕ, Px ξϕ = pn15Poly cPx px2 px3 ξϕ) :
    Tendsto (fun ξϕ ↦ A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ) * M4P η A0 (A0 ^ 2) ξϕ) (𝓝[>] 0) (𝓝 cLim) :=
  (hc ▸ (tendsto_pn15Poly cPy py2 py3).add (tendsto_pn15Poly cPx px2 px3)).congr'
    (Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
      dsimp only; rw [mul_assoc, mul_comm (ξϕ ^ (38 / 9 : ℝ)), hEq hA0 (pow_ne_zero 2 hA0)
        ((show a * A0 ^ 2 - b * A0 ^ 2 = (a - b) * A0 ^ 2 by ring) ▸ mul_ne_zero hab
          (pow_ne_zero 2 hA0)) hξ, hPy, hPx]; field_simp [hA0])

/-- Boundary scaling erratum for fixed `(A₀, A₂₀) = (A₀, A₀^2)`: `A₀^4 ξ_ϕ^{38/9}` times
verbatim Eqs. (47)–(49) converges to `87731/912`, `13641/608`, and `-655/608` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_scaled_M4Paper_errata (η A0 : ℝ) (hA0 : A0 ≠ 0) :
    Tendsto (fun ξϕ ↦ A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ) * nonSpinningM4Paper η A0 (A0 ^ 2) ξϕ)
      (𝓝[>] 0) (𝓝 (87731 / 912)) ∧ Tendsto (fun ξϕ ↦ A0 ^ 4 * ξϕ ^ (38 / 9 : ℝ) *
      spinningM4Paper η A0 (A0 ^ 2) ξϕ) (𝓝[>] 0) (𝓝 (13641 / 608)) ∧ Tendsto (fun ξϕ ↦ A0 ^ 4 *
      ξϕ ^ (38 / 9 : ℝ) * spinningJ4Paper η A0 (A0 ^ 2) ξϕ) (𝓝[>] 0) (𝓝 (-(655 / 608))) :=
  ⟨tendsto_scaled_paper_helper hA0 (by norm_num) nonSpinningM4Paper_eq (by norm_num) (fun _ ↦ rfl)
    (fun _ ↦ rfl), tendsto_scaled_paper_helper hA0 (by norm_num) spinningM4Paper_eq (by norm_num)
    (fun _ ↦ rfl) (fun _ ↦ rfl), tendsto_scaled_paper_helper hA0 (by norm_num) spinningJ4Paper_eq
    (by norm_num) (fun _ ↦ rfl) fun _ ↦ rfl⟩

private lemma diag_repaired_isBigO_helper {η a b : ℝ} (hab : a - b ≠ 0)
    {M4R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {M4P : ℝ → ℝ → ℝ → ℝ → ℝ} {M2 : ℝ → ℝ → ℝ → ℝ}
    {Py Px M2Fac Q4 Q2 : ℝ → ℝ} (hR : ∀ ξ₀, M4R η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀ =
      M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξ₀ - 2 * (pnB η ξ₀ / pnA2 η ξ₀) * M2 η (pnA η ξ₀) ξ₀)
    (hEq : ∀ {A0 A20 ξϕ}, A0 ≠ 0 → A20 ≠ 0 → a * A0 ^ 2 - b * A20 ≠ 0 → 0 < ξϕ →
      M4P η A0 A20 ξϕ * ξϕ ^ (38 / 9 : ℝ) = Py ξϕ / A0 ^ 4 + Px ξϕ / (A0 ^ 2 * A20))
    (hM2 : ∀ ξ₀ A0, M2 η A0 ξ₀ = M2Fac ξ₀ / (A0 ^ 2 * ξ₀ ^ (19 / 9 : ℝ)))
    (hF : M4FactorsBigO η Py Px M2Fac Q4 Q2) : (fun ξ₀ ↦ M4R η (pnA η ξ₀) (pnA2 η ξ₀)
      (pnB η ξ₀) ξ₀ - Q4 ξ₀) =O[𝓝[>] 0] fun ξ₀ ↦ ξ₀ ^ (4 / 3 : ℝ) :=
  have hd : (fun ξ₀ ↦ Px ξ₀ - 2 * pnBFactor η ξ₀ * M2Fac ξ₀) =O[𝓝[>] 0] fun ξ₀ ↦ ξ₀ ^ (4 / 3 : ℝ)
    := (hF.2.1.sub ((t_mul_O (tendsto_pn15Poly _ _ _ : Tendsto (pnBFactor η) (𝓝[>] 0) _)
      hF.2.2).const_mul_left 2)).congr_left fun _ ↦ by simp only [pnBFactor, pn15Poly]; ring
  ((t_mul_O (((tendsto_pnAF η).pow 4).inv₀ (by norm_num)) hF.1).add (t_mul_O
    ((((tendsto_pnAF η).pow 2).mul (tendsto_pnA2F η)).inv₀ (by norm_num)) hd)).congr'
    ((pn_diag_eq_of hab hEq).mono fun ξ₀ ⟨hξ, h1, h2, hE⟩ ↦ by
      dsimp only; rw [hR ξ₀, m4Repaired_pn_eq hξ hξ hE (hM2 ξ₀ (pnA η ξ₀)) h1 h2,
        div_self hξ.ne', Real.one_rpow, one_mul]; field_simp [h1, h2]; ring) EventuallyEq.rfl

/-- Boundary consistency (1.5PN): along `ξ_ϕ = ξ₀`, the repaired fourth-order coefficients
with `(A₀, A₂₀, B₀) = (pnA η ξ₀, pnA2 η ξ₀, pnB η ξ₀)` match `Q₄`, `Q_{χ4}`, `J_{Q4}`
to `O(ξ₀^{4/3})`. -/
theorem diagonal_M4Repaired_sub_Q4_isBigO (η : ℝ) :
    (fun ξ₀ ↦ nonSpinningM4Repaired η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀ - nonSpinningQ4 ξ₀)
      =O[𝓝[>] 0] (fun ξ₀ ↦ ξ₀ ^ (4 / 3 : ℝ)) ∧ (fun ξ₀ ↦ spinningM4Repaired η (pnA η ξ₀)
      (pnA2 η ξ₀) (pnB η ξ₀) ξ₀ - spinningMassQ4 ξ₀) =O[𝓝[>] 0] (fun ξ₀ ↦ ξ₀ ^ (4 / 3 : ℝ)) ∧
    (fun ξ₀ ↦ spinningJ4Repaired η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀ - spinningAngMomQ4 ξ₀)
      =O[𝓝[>] 0] fun ξ₀ ↦ ξ₀ ^ (4 / 3 : ℝ) :=
  ⟨diag_repaired_isBigO_helper (by norm_num) (fun _ ↦ rfl) nonSpinningM4Paper_eq
    (fun ξ₀ A0 ↦ nonSpinningM2_eq η A0 ξ₀) (nonSpinning_m4_factors_isBigO η),
   diag_repaired_isBigO_helper (by norm_num) (fun _ ↦ rfl) spinningM4Paper_eq
    (fun ξ₀ A0 ↦ spinningM2_eq η A0 ξ₀) (spinningMass_m4_factors_isBigO η),
   diag_repaired_isBigO_helper (by norm_num) (fun _ ↦ rfl) spinningJ4Paper_eq
    (fun ξ₀ A0 ↦ spinningJ2_eq η A0 ξ₀) (spinningAngMom_m4_factors_isBigO η)⟩

/-- Repaired boundary limits: at `ξ_ϕ = ξ₀ → 0⁺`, `nonSpinningM4Repaired`, `spinningM4Repaired`,
and `spinningJ4Repaired` (with `(A₀, A₂₀, B₀) = (pnA η ξ₀, pnA2 η ξ₀, pnB η ξ₀)`) recover the
exact Newtonian limits `180`, `573/8`, and `105/4`. -/
theorem tendsto_diagonal_M4Repaired (η : ℝ) :
    Tendsto (fun ξ₀ ↦ nonSpinningM4Repaired η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀)
      (𝓝[>] 0) (𝓝 180) ∧ Tendsto (fun ξ₀ ↦ spinningM4Repaired η (pnA η ξ₀) (pnA2 η ξ₀)
      (pnB η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 (573 / 8)) ∧ Tendsto (fun ξ₀ ↦ spinningJ4Repaired η
      (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 (105 / 4)) :=
  have ⟨h1, h2, h3⟩ := diagonal_M4Repaired_sub_Q4_isBigO η
  ⟨tendsto_of_sub_Q_isBigO 180 (102 / 5) h1 nonSpinningQ4_apply, tendsto_of_sub_Q_isBigO (573 / 8)
    (3445 / 191) h2 spinningMassQ4_apply, tendsto_of_sub_Q_isBigO (105 / 4) (556 / 35) h3
    spinningAngMomQ4_apply⟩

/-- Repaired boundary limits scaled by `pnA(ξ₀)^4 ξ₀^{38/9}`: at `ξ_ϕ = ξ₀ → 0⁺`,
`A₀^4 ξ₀^{38/9} * M4Repaired` converges to `180`, `573/8`, and `105/4`. -/
theorem tendsto_diagonal_scaled_M4Repaired (η : ℝ) :
    Tendsto (fun ξ₀ ↦ pnA η ξ₀ ^ 4 * ξ₀ ^ (38 / 9 : ℝ) * nonSpinningM4Repaired η (pnA η ξ₀)
      (pnA2 η ξ₀) (pnB η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 180) ∧ Tendsto (fun ξ₀ ↦ pnA η ξ₀ ^ 4 *
      ξ₀ ^ (38 / 9 : ℝ) * spinningM4Repaired η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀) (𝓝[>] 0)
      (𝓝 (573 / 8)) ∧ Tendsto (fun ξ₀ ↦ pnA η ξ₀ ^ 4 * ξ₀ ^ (38 / 9 : ℝ) * spinningJ4Repaired η
      (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξ₀) (𝓝[>] 0) (𝓝 (105 / 4)) :=
  have hsc : Tendsto (fun ξ₀ ↦ pnA η ξ₀ ^ 4 * ξ₀ ^ (38 / 9 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
    ((by norm_num : (1 : ℝ) ^ 4 = 1) ▸ (tendsto_pnAF η).pow 4).congr' (Eventually.mono
      self_mem_nhdsWithin fun ξ₀ hξ ↦ by dsimp only; rw [pnA_eq_rpow_mul, mul_pow,
        rpow_neg_19_18 hξ, rpow_38_9 hξ]; field_simp [(Real.rpow_pos_of_pos hξ _).ne'])
  have ⟨h1, h2, h3⟩ := tendsto_diagonal_M4Repaired η
  ⟨by simpa using hsc.mul h1, by simpa using hsc.mul h2, by simpa using hsc.mul h3⟩

private lemma rpow_23_of_cube {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ (3 : ℕ)) :
    x ^ (2 / 3 : ℝ) = y ^ 2 := by rw [h, ← Real.rpow_natCast y 3, ← Real.rpow_mul hy]; norm_num
private lemma rpow_23_1000 : (1 / 1000 : ℝ) ^ (2 / 3 : ℝ) = 1 / 100 :=
  (rpow_23_of_cube (by norm_num) (by norm_num : (1 / 1000 : ℝ) = (1 / 10 : ℝ) ^ 3)).trans
    (by norm_num)
private lemma m2_pos_of {M2 : ℝ → ℝ → ℝ → ℝ} {M2Fac : ℝ → ℝ} {η A0 ξ : ℝ} (hA0 : 0 < A0)
    (hξ : 0 < ξ) (hEq : M2 η A0 ξ = M2Fac ξ / (A0 ^ 2 * ξ ^ (19 / 9 : ℝ))) (hf : 0 < M2Fac ξ) :
    0 < M2 η A0 ξ := hEq ▸ div_pos hf (mul_pos (sq_pos_of_pos hA0) (Real.rpow_pos_of_pos hξ _))
private lemma lt_m4Rep_of_fac {M2 : ℝ → ℝ → ℝ → ℝ} {M2Fac : ℝ → ℝ} {η A0 A20 B0 ξ M4P M4R : ℝ}
    (hA0 : 0 < A0) (hA20 : 0 < A20) (hB0 : B0 < 0) (hξ : 0 < ξ) (hEq : M2 η A0 ξ = M2Fac ξ /
      (A0 ^ 2 * ξ ^ (19 / 9 : ℝ))) (hf : 0 < M2Fac ξ) (hR : M4R = M4P - 2 * (B0 / A20) *
      M2 η A0 ξ) : M4P < M4R := by
  have hpos :=
    mul_pos (mul_pos two_pos (div_pos (neg_pos.mpr hB0) hA20)) (m2_pos_of hA0 hξ hEq hf)
  linarith only [hpos, show M4R = M4P + 2 * (-B0 / A20) * M2 η A0 ξ by rw [hR]; ring]
private lemma pn_signs_of (η : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (h1 : 0 < pnAFactor η ξ)
    (h2 : 0 < pnA2Factor η ξ) (h3 : pnBFactor η ξ < 0) :
    0 < pnA η ξ ∧ 0 < pnA2 η ξ ∧ pnB η ξ < 0 := ⟨pnA_eq_rpow_mul η ξ ▸ mul_pos
  (Real.rpow_pos_of_pos hξ _) h1, pnA2_eq_rpow_mul η ξ ▸ mul_pos (Real.rpow_pos_of_pos hξ _) h2,
  pnB_eq_rpow_mul η ξ ▸ mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hξ _) h3⟩
private abbrev PnBox (η ξ₀ ξϕ al a2l bl qm : ℝ) : Prop := (0 < ξ₀ ∧ 0 < ξϕ ∧ 0 < al ∧ 0 < a2l ∧
  0 ≤ bl) ∧ (al < pnAFactor η ξ₀ ∧ pnAFactor η ξ₀ < 1) ∧ a2l < pnA2Factor η ξ₀ ∧ pnBFactor η ξ₀ <
  -bl ∧ (ξ₀ / ξϕ) ^ (19 / 9 : ℝ) ≤ qm
private lemma m4Rep_pos_box {η ξ₀ ξϕ a b al a2l bl qm : ℝ} (lPy lPx lM2f : ℝ)
    {M4R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {M4P : ℝ → ℝ → ℝ → ℝ → ℝ} {M2 : ℝ → ℝ → ℝ → ℝ}
    {Py Px M2Fac : ℝ → ℝ} (hdom : PnBox η ξ₀ ξϕ al a2l bl qm)
    (hR : M4R η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξϕ = M4P η (pnA η ξ₀) (pnA2 η ξ₀) ξϕ -
      2 * (pnB η ξ₀ / pnA2 η ξ₀) * M2 η (pnA η ξ₀) ξϕ)
    (hEq : ∀ {A0 A20 ξ}, A0 ≠ 0 → A20 ≠ 0 → a * A0 ^ 2 - b * A20 ≠ 0 → 0 < ξ →
      M4P η A0 A20 ξ * ξ ^ (38 / 9 : ℝ) = Py ξ / A0 ^ 4 + Px ξ / (A0 ^ 2 * A20))
    (hM2 : M2 η (pnA η ξ₀) ξϕ = M2Fac ξϕ / (pnA η ξ₀ ^ 2 * ξϕ ^ (19 / 9 : ℝ)))
    (hdenf : a * pnAFactor η ξ₀ ^ 2 - b * pnA2Factor η ξ₀ ≠ 0) (hpy : lPy < Py ξϕ)
    (hpx : lPx < Px ξϕ) (hm2f : lM2f < M2Fac ξϕ) (hb : 0 ≤ lPy ∧ lPx ≤ 0 ∧ 0 ≤ lM2f ∧
      0 ≤ min ((lPy * a2l + lPx) * qm) 0 + 2 * bl * lM2f * al ^ 2) :
    0 < M2 η (pnA η ξ₀) ξϕ ∧ 0 < M4R η (pnA η ξ₀) (pnA2 η ξ₀) (pnB η ξ₀) ξϕ := by
  rcases hdom with ⟨⟨hξ₀, hξ, hal0, ha2l0, hbl0⟩, haf, ha2f, hbf, hqr⟩
  rcases hb with ⟨hlpy, hlpx, hlm2, hsum⟩
  have ⟨hA0, hA20, _⟩ := pn_signs_of η hξ₀ (hal0.trans haf.1) (ha2l0.trans ha2f) (by linarith)
  have haf2 : al ^ 2 < pnAFactor η ξ₀ ^ 2 ∧ pnAFactor η ξ₀ ^ 2 < 1 :=
    ⟨by nlinarith only [hal0, haf.1], by nlinarith only [hal0, haf.1, haf.2]⟩
  have hs : lPy * a2l + lPx ≤ Py ξϕ * pnA2Factor η ξ₀ + Px ξϕ * pnAFactor η ξ₀ ^ 2 := by
    nlinarith only [hlpy, hlpx, hpy, hpx, ha2l0, ha2f, haf2.1, haf2.2]
  have h1 : min ((lPy * a2l + lPx) * qm) 0 ≤ (ξ₀ / ξϕ) ^ (19 / 9 : ℝ) * (Py ξϕ * pnA2Factor η ξ₀
      + Px ξϕ * pnAFactor η ξ₀ ^ 2) := by
    rcases le_or_gt 0 (Py ξϕ * pnA2Factor η ξ₀ + Px ξϕ * pnAFactor η ξ₀ ^ 2) with h | h
    · exact (min_le_right _ _).trans (by positivity)
    · exact (min_le_left _ _).trans (by nlinarith only [hqr, hs, h, (by positivity : (0 : ℝ) ≤
        (ξ₀ / ξϕ) ^ (19 / 9 : ℝ))])
  have hm : bl * lM2f < -(pnBFactor η ξ₀ * M2Fac ξϕ) := by nlinarith only [hbl0, hlm2, hbf, hm2f]
  have hm2 : bl * lM2f * al ^ 2 < -(pnBFactor η ξ₀ * M2Fac ξϕ * pnAFactor η ξ₀ ^ 2) :=
    ((mul_le_mul_of_nonneg_right hm.le (sq_nonneg al)).trans_lt (mul_lt_mul_of_pos_left haf2.1
      ((mul_nonneg hbl0 hlm2).trans_lt hm))).trans_eq (by ring)
  refine ⟨m2_pos_of hA0 hξ hM2 (hlm2.trans_lt hm2f), ?_⟩
  rw [hR, m4Repaired_pn_eq hξ₀ hξ (hEq hA0.ne' hA20.ne' (lin_pn_ne_zero hξ₀ hdenf) hξ) hM2
    (hal0.trans haf.1).ne' (ha2l0.trans ha2f).ne']
  exact mul_pos (div_pos (by positivity) (mul_pos (pow_pos (hal0.trans haf.1) 4)
    (ha2l0.trans ha2f))) (by linarith only [h1, hm2, hsum])

/-- Concrete rational witness for the omitted `-B(ξ_{ϕ,0})` erratum at `η = 1/4, ξ₀ = 1/1000`:
`spinningJ4Paper < 0 < spinningJ4Repaired` and all three `M4Paper ≠ M4Repaired`. -/
theorem omitted_B0_erratum_rational_witness :
    let η : ℝ := symMassRatio 1 1; let ξ₀ : ℝ := 1 / 1000
    let A0 := pnA η ξ₀; let A20 := pnA2 η ξ₀; let B0 := pnB η ξ₀
    0 < A0 ∧ 0 < A20 ∧ B0 < 0 ∧ nonSpinningM4Paper η A0 A20 ξ₀ < nonSpinningM4Repaired η A0 A20
      B0 ξ₀ ∧ spinningM4Paper η A0 A20 ξ₀ < spinningM4Repaired η A0 A20 B0 ξ₀ ∧ spinningJ4Paper η
      A0 A20 ξ₀ < 0 ∧ 0 < spinningJ4Repaired η A0 A20 B0 ξ₀ ∧ nonSpinningM4Paper η A0 A20 ξ₀ ≠
      nonSpinningM4Repaired η A0 A20 B0 ξ₀ ∧ spinningM4Paper η A0 A20 ξ₀ ≠ spinningM4Repaired η A0
      A20 B0 ξ₀ ∧ spinningJ4Paper η A0 A20 ξ₀ ≠ spinningJ4Repaired η A0 A20 B0 ξ₀ := by
  intro η ξ₀ A0 A20 B0; have hξ₀ : (0 : ℝ) < ξ₀ := by norm_num
  have hη : η = 1 / 4 := by simp [η, symMassRatio_apply]; norm_num
  have hpl := Real.pi_gt_three; have hpu := Real.pi_lt_four; have h23 := rpow_23_1000
  have ⟨⟨haf1, haf2⟩, ⟨ha2f1, ha2f2⟩, hbf, ⟨hj4py1, hj4py2⟩, ⟨hj4px1, hj4px2⟩, hm2f, hmc2f,
      hj2f⟩ : (98 / 100 < pnAFactor η ξ₀ ∧ pnAFactor η ξ₀ < 99 / 100) ∧ (96 / 100 <
      pnA2Factor η ξ₀ ∧ pnA2Factor η ξ₀ < 97 / 100) ∧ pnBFactor η ξ₀ < -(181 / 100) ∧ (20 <
      spinningJ4Py η ξ₀ ∧ spinningJ4Py η ξ₀ < 206 / 10) ∧ (-23 < spinningJ4Px η ξ₀ ∧
      spinningJ4Px η ξ₀ < -(225 / 10)) ∧ 0 < nonSpinningM2Fac η ξ₀ ∧ 0 < spinningM2Fac η ξ₀ ∧
      6 < spinningJ2Fac η ξ₀ := by
    simp only [ξ₀, pnAFactor, pnA2Factor, pnBFactor, spinningJ4Py, spinningJ4Px, nonSpinningM2Fac,
      spinningM2Fac, spinningJ2Fac, pn15Poly, hη, h23]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith only [hpl, hpu]
  have ⟨hA0, hA20, hB0⟩ := pn_signs_of η hξ₀ (by linarith) (by linarith) (by linarith)
  have hlt1 := lt_m4Rep_of_fac hA0 hA20 hB0 hξ₀ (nonSpinningM2_eq η A0 ξ₀) hm2f
    (nonSpinningM4Repaired_apply η A0 A20 B0 ξ₀)
  have hlt2 := lt_m4Rep_of_fac hA0 hA20 hB0 hξ₀ (spinningM2_eq η A0 ξ₀) hmc2f
    (spinningM4Repaired_apply η A0 A20 B0 ξ₀)
  have haf2l : (9604 / 10000 : ℝ) < pnAFactor η ξ₀ ^ 2 := by nlinarith only [haf1]
  have hden3f : 3323 * pnAFactor η ξ₀ ^ 2 - 3192 * pnA2Factor η ξ₀ ≠ 0 := by linarith
  have hj4p_neg : spinningJ4Paper η A0 A20 ξ₀ < 0 := by
    dsimp only [A0, A20]; rw [m4Paper_pn_eq hξ₀ hξ₀ (spinningJ4Paper_eq hA0.ne' hA20.ne'
      (lin_pn_ne_zero hξ₀ hden3f) hξ₀) (by linarith) (by linarith), div_self hξ₀.ne',
      Real.one_rpow, one_mul]
    exact div_neg_of_neg_of_pos (by nlinarith only [hj4py1, hj4py2, ha2f1, ha2f2, hj4px2, haf2l])
      (mul_pos (pow_pos (by linarith) 4) (by linarith))
  have hj4r_pos : 0 < spinningJ4Repaired η A0 A20 B0 ξ₀ := (m4Rep_pos_box 20 (-23) 6 (⟨⟨hξ₀, hξ₀,
    by norm_num, by norm_num, by norm_num⟩, ⟨haf1, by linarith⟩, ha2f1, hbf, by rw [div_self
    hξ₀.ne', Real.one_rpow]⟩ : PnBox η ξ₀ ξ₀ (98 / 100) (96 / 100) (181 / 100) 1)
    (spinningJ4Repaired_apply η A0 A20 B0 ξ₀) spinningJ4Paper_eq (spinningJ2_eq η _ _) hden3f
    hj4py1 hj4px1 hj2f (by norm_num)).2
  exact ⟨hA0, hA20, hB0, hlt1, hlt2, hj4p_neg, hj4r_pos, hlt1.ne, hlt2.ne,
    (hj4p_neg.trans hj4r_pos).ne⟩

/-- Joint non-vacuity of the physical parameter domain for Section 6 (`m₁ = 1`, `m₂ = 2`,
`χ = 1/2`, `eps = 1`, `ξ₀ = 1/8000`, `ξ_ϕ = 1/1000`, `e₀ = 1/10`). -/
theorem intended_domain_nonvacuity :
    ∃ m₁ m₂ χ eps ξ₀ ξϕ e₀ : ℝ, let η := symMassRatio m₁ m₂
      let A0 := pnA η ξ₀; let A20 := pnA2 η ξ₀; let B0 := pnB η ξ₀
      0 < m₁ ∧ 0 < m₂ ∧ 0 < η ∧ η ≤ 1 / 4 ∧ |χ| ≤ 1 ∧ (eps = 1 ∨ eps = -1) ∧ 0 < ξ₀ ∧ ξ₀ < ξϕ ∧
      ξϕ < 1 ∧ 0 < e₀ ∧ e₀ < 1 ∧ 0 < A0 ∧ 0 < A20 ∧ B0 < 0 ∧ 0 < pnA η ξϕ ∧ 0 < pnA2 η ξϕ ∧
      pnB η ξϕ < 0 ∧ 0 < nonSpinningEnhancement e₀ ∧ 0 < spinningMassEnhancement e₀ ∧
      0 < spinningAngMomEnhancement e₀ ∧ 0 < radialFreqOfAzimuthal η e₀ ξϕ ∧ 0 < nonSpinningM0 ξϕ
      ∧ 0 < nonSpinningM2 η A0 ξϕ ∧ 0 < nonSpinningM4Repaired η A0 A20 B0 ξϕ ∧ 0 < spinningM0 ξϕ
      ∧ 0 < spinningM2 η A0 ξϕ ∧ 0 < spinningM4Repaired η A0 A20 B0 ξϕ ∧ 0 < spinningJ0 ξϕ ∧
      0 < spinningJ2 η A0 ξϕ ∧ 0 < spinningJ4Repaired η A0 A20 B0 ξϕ ∧
      0 < avgNonSpinningMassFluxRepaired m₁ m₂ A0 A20 B0 e₀ ξϕ ∧
      avgSpinningMassFluxRepaired eps m₁ m₂ A0 A20 B0 e₀ ξϕ χ < 0 ∧
      avgSpinningAngMomFluxRepaired m₁ m₂ A0 A20 B0 e₀ ξϕ χ < 0 := by
  refine ⟨1, 2, 1 / 2, 1, 1 / 8000, 1 / 1000, 1 / 10, ?_⟩; intro η A0 A20 B0
  have hη : η = 2 / 9 := by dsimp only [η]; rw [symMassRatio_apply]; norm_num
  have ⟨hξ₀, hξ⟩ : (0 : ℝ) < 1 / 8000 ∧ (0 : ℝ) < 1 / 1000 := by norm_num
  have hpl := Real.pi_gt_three; have hpu := Real.pi_lt_four; have hx_23 := rpow_23_1000
  have hx0_23 : (1 / 8000 : ℝ) ^ (2 / 3 : ℝ) = 1 / 400 := (rpow_23_of_cube (by norm_num)
    (by norm_num : (1 / 8000 : ℝ) = (1 / 20 : ℝ) ^ 3)).trans (by norm_num)
  have ⟨haf0, ha2f0, hbf0, haf1, ha2f1, hbf1, hpy1, hpx1, hm2f1, hpy2, hpx2, hm2f2, hpy3, hpx3,
      hm2f3⟩ : (99 / 100 < pnAFactor η (1 / 8000) ∧ pnAFactor η (1 / 8000) < 1) ∧ (99 / 100 <
      pnA2Factor η (1 / 8000) ∧ pnA2Factor η (1 / 8000) < 1) ∧ pnBFactor η (1 / 8000) < -(182 /
      100) ∧ 0 < pnAFactor η (1 / 1000) ∧ 0 < pnA2Factor η (1 / 1000) ∧ pnBFactor η (1 / 1000) < 0
      ∧ 129 < nonSpinningM4Py η (1 / 1000) ∧ -66 < nonSpinningM4Px η (1 / 1000) ∧ 17 <
      nonSpinningM2Fac η (1 / 1000) ∧ 53 < spinningM4Py η (1 / 1000) ∧ -40 < spinningM4Px η
      (1 / 1000) ∧ 10 < spinningM2Fac η (1 / 1000) ∧ 20 < spinningJ4Py η (1 / 1000) ∧ -23 <
      spinningJ4Px η (1 / 1000) ∧ 6 < spinningJ2Fac η (1 / 1000) := by
    simp only [pnAFactor, pnA2Factor, pnBFactor, nonSpinningM4Py, nonSpinningM4Px,
      nonSpinningM2Fac, spinningM4Py, spinningM4Px, spinningM2Fac, spinningJ4Py, spinningJ4Px,
      spinningJ2Fac, pn15Poly, hη, hx0_23, hx_23]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hpl, hpu]
  have ⟨hA0, hA20, hB0⟩ := pn_signs_of η hξ₀ (by linarith) (by linarith) (by linarith)
  have ⟨hA1, hA21, hB1⟩ := pn_signs_of η hξ haf1 ha2f1 hbf1
  have ⟨hm0, hmc0, hj0⟩ : 0 < nonSpinningM0 (1 / 1000) ∧ 0 < spinningM0 (1 / 1000) ∧ 0 <
      spinningJ0 (1 / 1000) := by
    simp only [nonSpinningM0_apply, spinningM0_apply, spinningJ0_apply, hx_23]; norm_num
  have hdom : PnBox η (1 / 8000) (1 / 1000) (99 / 100) (99 / 100) (182 / 100) (1 / 64) :=
    ⟨⟨hξ₀, hξ, by norm_num, by norm_num, by norm_num⟩, haf0, ha2f0.1, hbf0,
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by norm_num : (2 : ℝ) ≤ 19 / 9)).trans_eq (by norm_num)⟩
  have ⟨hm2, hm4⟩ := m4Rep_pos_box 129 (-66) 17 hdom
    (nonSpinningM4Repaired_apply η A0 A20 B0 (1 / 1000)) nonSpinningM4Paper_eq
    (nonSpinningM2_eq η _ _) (ne_of_lt (by nlinarith only [haf0.1, haf0.2, ha2f0.1]))
    hpy1 hpx1 hm2f1 (by norm_num)
  have ⟨hmc2, hmc4⟩ := m4Rep_pos_box 53 (-40) 10 hdom
    (spinningM4Repaired_apply η A0 A20 B0 (1 / 1000)) spinningM4Paper_eq (spinningM2_eq η _ _)
    (ne_of_lt (by nlinarith only [haf0.1, haf0.2, ha2f0.1])) hpy2 hpx2 hm2f2 (by norm_num)
  have ⟨hj2, hj4⟩ := m4Rep_pos_box 20 (-23) 6 hdom
    (spinningJ4Repaired_apply η A0 A20 B0 (1 / 1000)) spinningJ4Paper_eq (spinningJ2_eq η _ _)
    (ne_of_gt (by nlinarith only [haf0.1, ha2f0.2])) hpy3 hpx3 hm2f3 (by norm_num)
  have h43 : (1 / 1000 : ℝ) ^ (4 / 3 : ℝ) = 1 / 10000 := by
    rw [show (4 / 3 : ℝ) = 2 / 3 + 2 / 3 by norm_num, Real.rpow_add hξ, hx_23]; norm_num
  refine ⟨?_, ?_, by rw [hη]; norm_num, by rw [hη]; norm_num, ?_, Or.inl rfl, ?_, ?_, ?_, ?_, ?_,
    hA0, hA20, hB0, hA1, hA21, hB1, (by rw [nonSpinningEnhancement_apply]; positivity),
    (by rw [spinningMassEnhancement_apply]; norm_num),
    (by rw [spinningAngMomEnhancement_apply]; positivity),
    (by rw [radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply, hη, hx_23, h43]
        norm_num), hm0, hm2, hm4, hmc0, hmc2, hmc4, hj0, hj2, hj4,
    (by rw [avgNonSpinningMassFluxRepaired_apply, totalMass_apply]
        linarith only [hm0, hm2, hm4]),
    (by rw [avgSpinningMassFluxRepaired_apply, totalMass_apply]
        linarith only [hmc0, hmc2, hmc4]),
    (by rw [avgSpinningAngMomFluxRepaired_apply, totalMass_apply]; linarith only [hj0, hj2, hj4])⟩
    <;> norm_num

end Papers.arxiv_2305_03771

end
