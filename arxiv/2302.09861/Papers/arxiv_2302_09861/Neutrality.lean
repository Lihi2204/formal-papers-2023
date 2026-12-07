module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Sun, Jin Xu, Junjie Zhou, "Effort
   Discrimination and Curvature of Contest Technology in Conflict Networks", arXiv:2302.09861
   (v2), https://arxiv.org/abs/2302.09861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09861.Equilibrium
public import Papers.arxiv_2302_09861.Examples
public import Papers.arxiv_2302_09861.UniformEquilibrium

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effort Neutrality and Characterization of Tullock Contest Technologies

This module formalizes Definition 1 (effort neutrality of a semi-symmetric conflict network
collection), the sufficiency of heterogeneous Tullock technologies for effort neutrality, Remark 2
(homogeneity of degree zero of the logit contest success function under Tullock technology), Lemma 2
(the weighted midpoint functional equation implying linearity of $h_m$), Theorem 2 (the necessity
of Tullock power technologies $f_k(x) = A_k x^{r_k}$ on $[0, \infty)$ with $A_k > 0$ and
$r_k \in (0, 1]$ whenever at least two battle sizes are realized), and concrete counterexamples
documenting the two boundary conditions in Theorem 2 in Lean with standard axioms.

## Main declarations

- **Effort neutrality (Definition 1)**: `IsEffortNeutral`, `isEffortNeutral_def`,
  `isEffortNeutral_iff`, `IsEffortNeutral.deEqmTotalEffort_eq_ueEqmTotalEffort`,
  `IsEffortNeutral.csf_eq`, `IsEffortNeutral.payoff_eq`, `isEffortNeutral_of_tullock`.
- **Homogeneity of Tullock CSF (Remark 2)**: `csf_smul_eq_of_tullock`.
- **Weighted midpoint functional equation (Lemma 2)**: `eq_inv_mul_of_weighted_mid_eq`.
- **Characterization of Tullock technologies (Theorem 2 & Footnote 10)**:
  `eq_tullockProdFn_of_invSemiElast_linear`, `invSemiElast_linear_iff_tullock`,
  `eq_tullockProdFn_of_isEffortNeutral`, `isEffortNeutral_iff_tullock`.
- **Boundary counterexamples (Errata)**: `singleBattleConflict`,
  `isSemiRegular_singleBattleConflict`, `isEffortNeutral_singleBattleConflict_prodFn1`,
  `not_exists_tullock_prodFn1`, `not_thm_neutrality_tullock_without_two_battleSizes`,
  `isEffortNeutral_triangleConflict_prodFn2`, `not_exists_unit_tullock_prodFn2`,
  `not_thm_neutrality_unit_tullock`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v2`):

- `\label{defn:neutrality}`: `IsEffortNeutral`,
  `IsEffortNeutral.deEqmTotalEffort_eq_ueEqmTotalEffort`, `IsEffortNeutral.csf_eq`,
  `IsEffortNeutral.payoff_eq`, `isEffortNeutral_of_tullock`.
- `\label{sec:neutrality}` (Remark 2): `csf_smul_eq_of_tullock`.
- `\label{lem:linear}`, `\label{eq:h_k}`: `eq_inv_mul_of_weighted_mid_eq`.
- `\label{thm:neutrality-tullock}`, `\label{eq:m&n}` (and Footnote 10):
  `eq_tullockProdFn_of_invSemiElast_linear`, `invSemiElast_linear_iff_tullock`,
  `eq_tullockProdFn_of_isEffortNeutral`, `isEffortNeutral_iff_tullock`,
  `isEffortNeutral_singleBattleConflict_prodFn1`, `not_exists_tullock_prodFn1`,
  `not_thm_neutrality_tullock_without_two_battleSizes`,
  `isEffortNeutral_triangleConflict_prodFn2`, `not_exists_unit_tullock_prodFn2`,
  `not_thm_neutrality_unit_tullock`.

## Formalization Notes

See `README.md#formalization-notes` for two boundary details in Theorem 2
(`\label{thm:neutrality-tullock}`, p. 11 / line 515 of `2023_0219_DeUe.tex`): (1) the proof
requires at least two distinct realized battle sizes (`2 ≤ cs.battleSizes.card`), as every
single-battle-size network is trivially effort neutral
(`isEffortNeutral_singleBattleConflict_prodFn1`,
`not_thm_neutrality_tullock_without_two_battleSizes`); and (2) neutrality determines
$f_k(x) = A_k x^{r_k}$ up to an arbitrary positive scale factor $A_k > 0$
(`isEffortNeutral_triangleConflict_prodFn2`, `not_exists_unit_tullock_prodFn2`,
`not_thm_neutrality_unit_tullock`), as shown in the paper's own proof (line 764) rather than
fixing $A_k = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section PowerTechnologyHelper

private lemma isContestProdFn_of_eqOn_Ici_tullock {f : ℝ → ℝ} {A r : ℝ}
    (hA : 0 < A) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (heq : ∀ ⦃x : ℝ⦄, 0 ≤ x → f x = A * x ^ r) :
    IsContestProdFn f := by
  have htull := isContestProdFn_tullockProdFn hA hr0 hr1
  have hev_Ici : f =ᶠ[nhdsWithin 0 (Set.Ici 0)] tullockProdFn A r := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [heq (Set.mem_Ici.mp hx), tullockProdFn_apply]
  have hev_pos : ∀ ⦃x : ℝ⦄, 0 < x → f =ᶠ[nhds x] tullockProdFn A r := by
    intro x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [heq hy.le, tullockProdFn_apply]
  have hderiv_ev : ∀ ⦃x : ℝ⦄, 0 < x → deriv f =ᶠ[nhds x] deriv (tullockProdFn A r) := by
    intro x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (hev_pos hy).deriv_eq
  refine
    { map_zero := by rw [heq le_rfl, Real.zero_rpow hr0.ne', mul_zero]
      continuousWithinAt_zero :=
        (htull.continuousWithinAt_zero.congr_of_eventuallyEq hev_Ici
          (by rw [heq le_rfl, Real.zero_rpow hr0.ne', mul_zero,
            tullockProdFn_apply, Real.zero_rpow hr0.ne', mul_zero]))
      differentiableAt_pos := fun x hx ↦
        (htull.differentiableAt_pos hx).congr_of_eventuallyEq (hev_pos hx)
      deriv_pos := fun x hx ↦ by
        rw [(hev_pos hx).deriv_eq]
        exact htull.deriv_pos hx
      differentiableAt_deriv_pos := fun x hx ↦
        (htull.differentiableAt_deriv_pos hx).congr_of_eventuallyEq (hderiv_ev hx)
      deriv_deriv_nonpos := fun x hx ↦ by
        rw [(hderiv_ev hx).deriv_eq]
        exact htull.deriv_deriv_nonpos hx }

private lemma invSemiElast_eq_of_eqOn_Ici_tullock {f : ℝ → ℝ} {A r : ℝ}
    (hA : 0 < A) (hr0 : 0 < r) (heq : ∀ ⦃x : ℝ⦄, 0 ≤ x → f x = A * x ^ r)
    {x : ℝ} (hx : 0 < x) :
    invSemiElast f x = x / r := by
  have hev : f =ᶠ[nhds x] tullockProdFn A r := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [heq hy.le, tullockProdFn_apply]
  rw [invSemiElast_apply, heq hx.le, hev.deriv_eq, ← tullockProdFn_apply,
    ← invSemiElast_apply]
  exact invSemiElast_tullockProdFn hA hr0 hx

end PowerTechnologyHelper

section NeutralityDefinition

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- **Definition 1**: Given a semi-regular conflict structure `cs`,
size-determined production functions `(f_k)_{k \in \mathcal{K}}`, and a cost function `C`, the
collection $\mathcal{H}(\mathcal{N}, \mathcal{T}, \bm{\Gamma}, (f_k)_{k \in \mathcal{K}}, C)$
obtained by varying all positive size-determined prize vectors `(v_k)_{k \in \mathcal{K}}` is
*(effort) neutral* if for every such prize vector, each player exerts the same total effort in the
unique discriminatory-effort equilibrium as in the unique uniform-effort equilibrium. -/
def IsEffortNeutral (cs : ConflictStructure ι τ) (f : ℕ → ℝ → ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ (v : ℕ → ℝ), (∀ k ∈ cs.battleSizes, 0 < v k) →
    ∀ i : ι,
      deTotalEffort cs (deEqmProfile ⟨cs, f, v, C⟩) i =
        deTotalEffort cs (ueEmbed cs (ueEqmProfile ⟨cs, f, v, C⟩)) i

/-- Definitional equality for `IsEffortNeutral`. -/
theorem isEffortNeutral_def (cs : ConflictStructure ι τ) (f : ℕ → ℝ → ℝ) (C : ℝ → ℝ) :
    IsEffortNeutral cs f C =
      ∀ (v : ℕ → ℝ), (∀ k ∈ cs.battleSizes, 0 < v k) →
        ∀ i : ι,
          deTotalEffort cs (deEqmProfile ⟨cs, f, v, C⟩) i =
            deTotalEffort cs (ueEmbed cs (ueEqmProfile ⟨cs, f, v, C⟩)) i :=
  rfl

/-- Unfolding equivalence for `IsEffortNeutral`. -/
@[simp, grind =]
theorem isEffortNeutral_iff {cs : ConflictStructure ι τ} {f : ℕ → ℝ → ℝ} {C : ℝ → ℝ} :
    IsEffortNeutral cs f C ↔
      ∀ (v : ℕ → ℝ), (∀ k ∈ cs.battleSizes, 0 < v k) →
        ∀ i : ι,
          deTotalEffort cs (deEqmProfile ⟨cs, f, v, C⟩) i =
            deTotalEffort cs (ueEmbed cs (ueEqmProfile ⟨cs, f, v, C⟩)) i :=
  Iff.rfl

/-- In an effort-neutral collection, `deEqmTotalEffort net = ueEqmTotalEffort net` for every
positive prize vector `v`. -/
theorem IsEffortNeutral.deEqmTotalEffort_eq_ueEqmTotalEffort
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {v : ℕ → ℝ} (hv : ∀ k ∈ cs.battleSizes, 0 < v k) :
    deEqmTotalEffort ⟨cs, f, v, C⟩ = ueEqmTotalEffort ⟨cs, f, v, C⟩ := by
  let net : SemiSymmetricNetwork ι τ := ⟨cs, f, v, C⟩
  have : IsWeakSemiSymmetricNetwork net := ⟨hsemi, hf, hv, hC⟩
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide)
    (IsSemiRegular.two_le_card_players (cs := cs)))
  have hi := hneut v hv i₀
  change deTotalEffort net.toConflictStructure (deEqmProfile net) i₀ =
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure (ueEqmProfile net)) i₀
    at hi
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply] at hi
  exact hi

/-- In an effort-neutral collection, every player has the exact same winning probability in every
battle under DE and UE. -/
theorem IsEffortNeutral.csf_eq
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    {v : ℕ → ℝ} (hv : ∀ k ∈ cs.battleSizes, 0 < v k)
    (i : ι) (t : τ) (ht : cs.participates i t = true) :
    let net : SemiSymmetricNetwork ι τ := ⟨cs, f, v, C⟩
    csf net (deEqmProfile net) i t ht =
      csf net (ueEmbed cs (ueEqmProfile net)) i t ht := by
  intro net
  have : IsWeakSemiSymmetricNetwork net := ⟨hsemi, hf, hv, hC⟩
  have hkt : cs.battleSize t ∈ cs.battleSizes := ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  rw [deEqmProfile_def,
    csf_semiSymmProfile_of_pos net (ht := ht) (hv := deEqmEffort_pos net hkt),
    show ueEmbed cs (ueEqmProfile net) = semiSymmProfile cs (fun _ ↦ ueEqmEffort net) from rfl,
    csf_semiSymmProfile_of_pos net (ht := ht) (hv := ueEqmEffort_pos net)]

/-- In an effort-neutral collection, every player obtains the exact same expected payoff under DE
and UE. -/
theorem IsEffortNeutral.payoff_eq
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {v : ℕ → ℝ} (hv : ∀ k ∈ cs.battleSizes, 0 < v k)
    (i : ι) :
    let net : SemiSymmetricNetwork ι τ := ⟨cs, f, v, C⟩
    dePayoff net i (deEqmProfile net) = uePayoff net i (ueEqmProfile net) := by
  intro net
  have : IsWeakSemiSymmetricNetwork net := ⟨hsemi, hf, hv, hC⟩
  rw [deEqmPayoff_eq net i, ueEqmPayoff_eq net i, hneut.deEqmTotalEffort_eq_ueEqmTotalEffort hf hv]

/-- **Sufficiency of heterogeneous Tullock technologies**: if every
size-determined production function has the Tullock form $f_k(x) = A_k x^{r_k}$ on $[0, \infty)$
with $A_k > 0$ and $r_k \in (0, 1]$, then the collection $\mathcal{H}$ is effort neutral. -/
theorem isEffortNeutral_of_tullock
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ} {C : ℝ → ℝ}
    [hC : IsCostFn C]
    (htull : ∀ k ∈ cs.battleSizes,
      ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = A * x ^ r) :
    IsEffortNeutral cs f C := by
  intro v hv i
  have hf_valid : ∀ k ∈ cs.battleSizes, IsContestProdFn (f k) := by
    intro k hk
    obtain ⟨A, r, hA, hr0, hr1, hfk⟩ := htull k hk
    exact isContestProdFn_of_eqOn_Ici_tullock hA hr0 hr1 hfk
  let net : SemiSymmetricNetwork ι τ := ⟨cs, f, v, C⟩
  have : IsSemiSymmetricNetwork net :=
    { semiRegular := hsemi, prize_pos := hv, cost_valid := hC, prodFn_valid := hf_valid }
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have hmc_de_pos : 0 < deEqmMarginalCost net := deEqmMarginalCost_pos net
  have hmc_ue_pos : 0 < ueEqmMarginalCost net := ueEqmMarginalCost_pos net
  let A : ℕ → ℝ := fun k ↦ if hk : k ∈ cs.battleSizes then Classical.choose (htull k hk) else 1
  let r : ℕ → ℝ := fun k ↦
    if hk : k ∈ cs.battleSizes then Classical.choose (Classical.choose_spec (htull k hk)) else 1
  have hr_spec : ∀ k (hk : k ∈ cs.battleSizes),
      0 < A k ∧ 0 < r k ∧ r k ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = A k * x ^ r k := by
    intro k hk
    simp only [A, r, hk, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (htull k hk))
  set W := ∑ k ∈ cs.battleSizes,
    (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) * r k
  have hW_pos : 0 < W := by
    obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
    have hk2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk₀
    have hdeg0 : (1 : ℝ) ≤ (cs.deg k₀ : ℝ) := by
      exact_mod_cast mem_battleSizes_iff_deg_pos.mp hk₀
    obtain ⟨_, hr'0, _, _⟩ := hr_spec k₀ hk₀
    have ht0 : 0 < (cs.deg k₀ : ℝ) * v k₀ * (((k₀ : ℝ) - 1) / (k₀ : ℝ) ^ 2) * r k₀ :=
      mul_pos (mul_pos (mul_pos (by linarith) (hv k₀ hk₀))
        (div_pos (by linarith) (sq_pos_of_pos (by linarith)))) hr'0
    exact lt_of_lt_of_le ht0
      (Finset.single_le_sum
        (f := fun k ↦ (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) * r k)
        (fun k hk ↦ by
          have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
          obtain ⟨_, hr0', _, _⟩ := hr_spec k hk
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv k hk).le)
            (div_nonneg (by linarith) (sq_nonneg _))) hr0'.le) hk₀)
  have hsum_de : deEqmTotalEffort net = W / deEqmMarginalCost net := by
    rw [deEqmTotalEffort_eq net]
    have hterm : ∀ k ∈ cs.battleSizes,
        (cs.deg k : ℝ) * deEqmEffort net k =
          (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) * r k /
            deEqmMarginalCost net := by
      intro k hk
      obtain ⟨hA, hr'0, _, hfk'⟩ := hr_spec k hk
      have hfoc := deEqmEffort_invSemiElast_foc net hk
      have hx_pos : 0 < deEqmEffort net k := deEqmEffort_pos net hk
      change v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deEqmMarginalCost net =
        invSemiElast (f k) (deEqmEffort net k) at hfoc
      rw [invSemiElast_eq_of_eqOn_Ici_tullock hA hr'0 hfk' hx_pos] at hfoc
      have hxk_ne : deEqmEffort net k ≠ 0 := hx_pos.ne'
      have hr'_ne : r k ≠ 0 := hr'0.ne'
      have hmc_ne : deEqmMarginalCost net ≠ 0 := hmc_de_pos.ne'
      field_simp at hfoc ⊢
      rw [← hfoc]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum_ue : ueEqmTotalEffort net = W / (ueEqmMarginalCost net / totalDeg cs) := by
    have hfoc := ueEqmEffort_invSemiElast_foc net
    have hxu_pos : 0 < ueEqmEffort net := ueEqmEffort_pos net
    have hterm : ∀ k ∈ cs.battleSizes,
        (cs.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
            invSemiElast (net.prodFn k) (ueEqmEffort net) =
          (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) * r k /
            ueEqmEffort net := by
      intro k hk
      obtain ⟨hA, hr'0, _, hfk'⟩ := hr_spec k hk
      change (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
          invSemiElast (f k) (ueEqmEffort net) =
        (cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) * r k / ueEqmEffort net
      rw [invSemiElast_eq_of_eqOn_Ici_tullock hA hr'0 hfk' hxu_pos]
      have hxu_ne : ueEqmEffort net ≠ 0 := hxu_pos.ne'
      have hr'_ne : r k ≠ 0 := hr'0.ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div] at hfoc
    change W / ueEqmEffort net = ueEqmMarginalCost net at hfoc
    have hxu_ne : ueEqmEffort net ≠ 0 := hxu_pos.ne'
    have hdeg_ne : totalDeg cs ≠ 0 := hdeg_pos.ne'
    rw [ueEqmTotalEffort_apply]
    rw [div_eq_iff hxu_ne] at hfoc
    rw [eq_div_iff (div_ne_zero hmc_ue_pos.ne' hdeg_ne), hfoc]
    change totalDeg cs * ueEqmEffort net * (ueEqmMarginalCost net / totalDeg cs) =
      ueEqmMarginalCost net * ueEqmEffort net
    field_simp
  have htot_eq : deEqmTotalEffort net = ueEqmTotalEffort net := by
    by_contra hne
    have hmc_eq_iff : deEqmMarginalCost net = ueEqmMarginalCost net / totalDeg cs := by
      have hderiv_eq : deriv C (deEqmTotalEffort net) = deriv C (ueEqmTotalEffort net) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exfalso
          have hdl : deriv C (deEqmTotalEffort net) ≤ deriv C (ueEqmTotalEffort net) := by
            rw [← derivWithin_cost_eq_deriv (deEqmTotalEffort_pos net),
              ← derivWithin_cost_eq_deriv (ueEqmTotalEffort_pos net)]
            exact monotoneOn_derivWithin_cost
              (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le)
              (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le) hlt.le
          have hmle : deEqmMarginalCost net ≤ ueEqmMarginalCost net / totalDeg cs := by
            rw [deEqmMarginalCost_apply, ueEqmMarginalCost_apply, le_div_iff₀ hdeg_pos]
            exact mul_le_mul_of_nonneg_right hdl hdeg_pos.le
          have hsum_ge : ueEqmTotalEffort net ≤ deEqmTotalEffort net := by
            rw [hsum_de, hsum_ue]
            exact div_le_div_of_nonneg_left hW_pos.le hmc_de_pos hmle
          linarith
        · exfalso
          have hdl : deriv C (ueEqmTotalEffort net) ≤ deriv C (deEqmTotalEffort net) := by
            rw [← derivWithin_cost_eq_deriv (ueEqmTotalEffort_pos net),
              ← derivWithin_cost_eq_deriv (deEqmTotalEffort_pos net)]
            exact monotoneOn_derivWithin_cost
              (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le)
              (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le) hgt.le
          have hmle : ueEqmMarginalCost net / totalDeg cs ≤ deEqmMarginalCost net := by
            rw [deEqmMarginalCost_apply, ueEqmMarginalCost_apply, div_le_iff₀ hdeg_pos]
            exact mul_le_mul_of_nonneg_right hdl hdeg_pos.le
          have hsum_ge : deEqmTotalEffort net ≤ ueEqmTotalEffort net := by
            rw [hsum_de, hsum_ue]
            exact div_le_div_of_nonneg_left hW_pos.le (div_pos hmc_ue_pos hdeg_pos) hmle
          linarith
      rw [deEqmMarginalCost_apply, ueEqmMarginalCost_apply, mul_div_cancel_right₀ _ hdeg_pos.ne']
      exact hderiv_eq
    rw [hsum_de, hsum_ue, hmc_eq_iff] at hne
    exact hne rfl
  change deTotalEffort net.toConflictStructure (deEqmProfile net) i =
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure (ueEqmProfile net)) i
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply,
    ← ueEqmTotalEffort_apply (net := net)]
  exact htot_eq

end NeutralityDefinition

section TullockHomogeneity

/-- **Remark 2**: Homogeneity of degree zero of the logit contest
success function under Tullock technology. If battle $t$ has production function
$f_k(x) = A x^r$ on $[0, \infty)$ with $A > 0$ and $r > 0$, then scaling all efforts by any
$c > 0$ leaves every participant's winning probability in battle $t$ unchanged. -/
theorem csf_smul_eq_of_tullock {ι τ : Type*} [Fintype ι]
    (net : SemiSymmetricNetwork ι τ) {x : DEProfile net.toConflictStructure}
    (hx : ∀ (j : ι) (s : {s : τ // net.toConflictStructure.participates j s = true}), 0 ≤ x j s)
    {i : ι} {t : τ} (ht : net.toConflictStructure.participates i t = true)
    {A r : ℝ}
    (htull : ∀ ⦃y : ℝ⦄, 0 ≤ y → net.prodFn (net.toConflictStructure.battleSize t) y = A * y ^ r)
    {c : ℝ} (hc : 0 < c) :
    csf net (fun j s ↦ c * x j s) i t ht = csf net x i t ht := by
  have hcr_pos : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  have hterm : ∀ j : ι,
      (if h : net.toConflictStructure.participates j t = true then
          net.prodFn (net.toConflictStructure.battleSize t) (c * x j ⟨t, h⟩) else 0) =
        c ^ r * (if h : net.toConflictStructure.participates j t = true then
          net.prodFn (net.toConflictStructure.battleSize t) (x j ⟨t, h⟩) else 0) := by
    intro j
    split_ifs with h
    · rw [htull (mul_nonneg hc.le (hx j ⟨t, h⟩)), htull (hx j ⟨t, h⟩),
        Real.mul_rpow hc.le (hx j ⟨t, h⟩)]
      ring
    · rw [mul_zero]
  have hsum : deBattleSum net (fun j s ↦ c * x j s) t = c ^ r * deBattleSum net x t := by
    rw [deBattleSum_apply, deBattleSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  simp only [csf_apply, hsum, mul_eq_zero, hcr_pos.ne', false_or]
  split_ifs
  · rfl
  · rw [htull (mul_nonneg hc.le (hx i ⟨t, ht⟩)), htull (hx i ⟨t, ht⟩),
      Real.mul_rpow hc.le (hx i ⟨t, ht⟩),
      show A * (c ^ r * x i ⟨t, ht⟩ ^ r) = c ^ r * (A * x i ⟨t, ht⟩ ^ r) by ring,
      mul_div_mul_left _ _ hcr_pos.ne']

end TullockHomogeneity

section WeightedMidpointLemma

/-- **Lemma 2**: Let $d_m, d_n > 0$ and let
$h_m : \mathbb{R} \to \mathbb{R}$ be continuous and strictly positive on $(0, \infty)$ with
$\lim_{z \to 0^+} h_m(z) = 0$. If
$$(d_m + d_n) \cdot h_m\Bigl(\frac{d_m z_m + d_n z_n}{d_m + d_n}\Bigr) =
  d_m \cdot h_m(z_m) + d_n \cdot h_m(z_n)$$
for all $z_m > 0$ and $z_n > 0$, then $h_m(z) = \frac{1}{r_m} z$ on $(0, \infty)$ for some
$r_m > 0$. -/
theorem eq_inv_mul_of_weighted_mid_eq {dm dn : ℝ} (hdm : 0 < dm) (hdn : 0 < dn)
    {hm : ℝ → ℝ} (hcont : ContinuousOn hm (Set.Ioi 0))
    (hpos : ∀ ⦃z : ℝ⦄, 0 < z → 0 < hm z)
    (htend0 : Filter.Tendsto hm (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hmid : ∀ ⦃zm zn : ℝ⦄, 0 < zm → 0 < zn →
      (dm + dn) * hm ((dm * zm + dn * zn) / (dm + dn)) = dm * hm zm + dn * hm zn) :
    ∃ rm : ℝ, 0 < rm ∧ ∀ ⦃z : ℝ⦄, 0 < z → hm z = (1 / rm) * z := by
  have hdsum_pos : 0 < dm + dn := add_pos hdm hdn
  have hdsum_ne : dm + dn ≠ 0 := hdsum_pos.ne'
  have hscale_left : ∀ ⦃zm : ℝ⦄, 0 < zm →
      (dm + dn) * hm (dm * zm / (dm + dn)) = dm * hm zm := by
    intro zm hzm
    have hpt_pos : 0 < dm * zm / (dm + dn) := div_pos (mul_pos hdm hzm) hdsum_pos
    have harg : Filter.Tendsto (fun zn : ℝ ↦ (dm * zm + dn * zn) / (dm + dn))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (dm * zm / (dm + dn)) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun zn : ℝ ↦ (dm * zm + dn * zn) / (dm + dn)) 0 :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div_const _)
        simpa [mul_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with zn hzn
        exact Set.mem_Ioi.mpr (div_pos (add_pos (mul_pos hdm hzm)
          (mul_pos hdn (Set.mem_Ioi.mp hzn))) hdsum_pos)
    have hlhs : Filter.Tendsto
        (fun zn : ℝ ↦ (dm + dn) * hm ((dm * zm + dn * zn) / (dm + dn)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((dm + dn) * hm (dm * zm / (dm + dn)))) :=
      Filter.Tendsto.const_mul (dm + dn) ((hcont _ (Set.mem_Ioi.mpr hpt_pos)).tendsto.comp harg)
    have hrhs : Filter.Tendsto (fun zn : ℝ ↦ dm * hm zm + dn * hm zn)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (dm * hm zm)) := by
      simpa [mul_zero, add_zero] using
        Filter.Tendsto.const_add (dm * hm zm) (Filter.Tendsto.const_mul dn htend0)
    have hev : (fun zn : ℝ ↦ (dm + dn) * hm ((dm * zm + dn * zn) / (dm + dn))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun zn : ℝ ↦ dm * hm zm + dn * hm zn := by
      filter_upwards [self_mem_nhdsWithin] with zn hzn
      exact hmid hzm (Set.mem_Ioi.mp hzn)
    exact tendsto_nhds_unique (hlhs.congr' hev) hrhs
  have hscale_right : ∀ ⦃zn : ℝ⦄, 0 < zn →
      (dm + dn) * hm (dn * zn / (dm + dn)) = dn * hm zn := by
    intro zn hzn
    have hpt_pos : 0 < dn * zn / (dm + dn) := div_pos (mul_pos hdn hzn) hdsum_pos
    have harg : Filter.Tendsto (fun zm : ℝ ↦ (dm * zm + dn * zn) / (dm + dn))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (dn * zn / (dm + dn)) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun zm : ℝ ↦ (dm * zm + dn * zn) / (dm + dn)) 0 :=
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div_const _)
        simpa [mul_zero, zero_add] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with zm hzm
        exact Set.mem_Ioi.mpr (div_pos (add_pos (mul_pos hdm (Set.mem_Ioi.mp hzm))
          (mul_pos hdn hzn)) hdsum_pos)
    have hlhs : Filter.Tendsto
        (fun zm : ℝ ↦ (dm + dn) * hm ((dm * zm + dn * zn) / (dm + dn)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((dm + dn) * hm (dn * zn / (dm + dn)))) :=
      Filter.Tendsto.const_mul (dm + dn) ((hcont _ (Set.mem_Ioi.mpr hpt_pos)).tendsto.comp harg)
    have hrhs : Filter.Tendsto (fun zm : ℝ ↦ dm * hm zm + dn * hm zn)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (dn * hm zn)) := by
      simpa [mul_zero, zero_add] using
        Filter.Tendsto.add_const (dn * hm zn) (Filter.Tendsto.const_mul dm htend0)
    have hev : (fun zm : ℝ ↦ (dm + dn) * hm ((dm * zm + dn * zn) / (dm + dn))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun zm : ℝ ↦ dm * hm zm + dn * hm zn := by
      filter_upwards [self_mem_nhdsWithin] with zm hzm
      exact hmid (Set.mem_Ioi.mp hzm) hzn
    exact tendsto_nhds_unique (hlhs.congr' hev) hrhs
  have hadd : ∀ ⦃y y' : ℝ⦄, 0 < y → 0 < y' → hm (y + y') = hm y + hm y' := by
    intro y y' hy hy'
    set zm := (dm + dn) * y / dm
    set zn := (dm + dn) * y' / dn
    have hzm : 0 < zm := div_pos (mul_pos hdsum_pos hy) hdm
    have hzn : 0 < zn := div_pos (mul_pos hdsum_pos hy') hdn
    have hdm_ne : dm ≠ 0 := hdm.ne'
    have hdn_ne : dn ≠ 0 := hdn.ne'
    have h1 : dm * zm / (dm + dn) = y := by dsimp only [zm]; field_simp
    have h2 : dn * zn / (dm + dn) = y' := by dsimp only [zn]; field_simp
    have h3 : (dm * zm + dn * zn) / (dm + dn) = y + y' := by
      dsimp only [zm, zn]; field_simp
    have heq := hmid hzm hzn
    rw [h3, ← hscale_left hzm, ← hscale_right hzn, h1, h2, ← mul_add] at heq
    exact mul_left_cancel₀ hdsum_ne heq
  have hmono : StrictMonoOn hm (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hdiff_pos : 0 < y - x := sub_pos.mpr hxy
    have heq : hm y = hm x + hm (y - x) := by
      simpa [add_sub_cancel] using hadd hx hdiff_pos
    linarith [hpos hdiff_pos]
  have hnat : ∀ (k : ℕ) ⦃x : ℝ⦄, 0 < x → hm ((k + 1 : ℕ) * x) = (k + 1 : ℕ) * hm x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) * x := by positivity
      have hrew : ((k + 1 + 1 : ℕ) : ℝ) * x = (k + 1 : ℕ) * x + x := by push_cast; ring
      rw [hrew, hadd hk1 hx, ih hx]
      push_cast
      ring
  set c := hm 1
  have hc_pos : 0 < c := hpos zero_lt_one
  have hrat : ∀ (p q : ℕ), hm (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) =
      c * (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) := by
    intro p q
    set x := ((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := by positivity
    have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 := hnat q hx_pos
    have hqx : ((q + 1 : ℕ) : ℝ) * x = ((p + 1 : ℕ) : ℝ) * 1 := by
      dsimp only [x]; field_simp
    rw [hqx, hnat p zero_lt_one] at h1
    dsimp only [c, x] at h1 ⊢
    field_simp at h1 ⊢
    linarith
  have hlin_c : ∀ ⦃z : ℝ⦄, 0 < z → hm z = c * z := by
    intro z hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn ((div_lt_iff₀ hc_pos).mpr (by linarith : hm z < z * c))
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (div_pos (hpos hz) hc_pos) hq1
      have hq_num_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_pos)
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt hq_num_pos)
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
      have hq_eq : (q : ℝ) = ((p + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
        rw [Rat.cast_def, hs, Nat.cast_succ]
        have hnum : (q.num : ℝ) = ((p + 1 : ℕ) : ℝ) := by
          have : q.num = (p + 1 : ℕ) := by omega
          exact_mod_cast this
        rw [hnum]
      have hmq : hm (q : ℝ) = c * (q : ℝ) := by rw [hq_eq, hrat p s]
      have hle := hmono (Set.mem_Ioi.mpr hq_pos) (Set.mem_Ioi.mpr hz) hq2
      rw [hmq] at hle
      have hq1' := (div_lt_iff₀ hc_pos).mp hq1
      linarith
    · obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn ((lt_div_iff₀ hc_pos).mpr (by linarith : z * c < hm z))
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hz hq1
      have hq_num_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_pos)
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt hq_num_pos)
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
      have hq_eq : (q : ℝ) = ((p + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
        rw [Rat.cast_def, hs, Nat.cast_succ]
        have hnum : (q.num : ℝ) = ((p + 1 : ℕ) : ℝ) := by
          have : q.num = (p + 1 : ℕ) := by omega
          exact_mod_cast this
        rw [hnum]
      have hmq : hm (q : ℝ) = c * (q : ℝ) := by rw [hq_eq, hrat p s]
      have hle := hmono (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr hq_pos) hq1
      rw [hmq] at hle
      have hq2' := (lt_div_iff₀ hc_pos).mp hq2
      linarith
  refine ⟨1 / c, div_pos zero_lt_one hc_pos, fun z hz ↦ ?_⟩
  rw [hlin_c hz, one_div_one_div]

end WeightedMidpointLemma

section TullockNecessity

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

private lemma sum_deg_ratio_invSemiElast_eq_totalDeg
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {v : ℕ → ℝ} (hv : ∀ k ∈ cs.battleSizes, 0 < v k) :
    let net : SemiSymmetricNetwork ι τ := ⟨cs, f, v, C⟩
    ∑ k ∈ cs.battleSizes,
        (cs.deg k : ℝ) * invSemiElast (f k) (deEqmEffort net k) /
          invSemiElast (f k) (ueEqmEffort net) =
      totalDeg cs := by
  intro net
  have : IsWeakSemiSymmetricNetwork net := ⟨hsemi, hf, hv, hC⟩
  have htot_eq : deEqmTotalEffort net = ueEqmTotalEffort net :=
    hneut.deEqmTotalEffort_eq_ueEqmTotalEffort hf hv
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have hmc_de_pos : 0 < deEqmMarginalCost net := deEqmMarginalCost_pos net
  have hmc_ue_pos : 0 < ueEqmMarginalCost net := ueEqmMarginalCost_pos net
  have hmc_rel : ueEqmMarginalCost net = deEqmMarginalCost net * totalDeg cs := by
    rw [ueEqmMarginalCost_apply, deEqmMarginalCost_apply, htot_eq]
  have hue_foc := ueEqmEffort_invSemiElast_foc net
  rw [hmc_rel] at hue_foc
  have hue_div :
      (∑ k ∈ net.toConflictStructure.battleSizes,
          (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
            invSemiElast (net.prodFn k) (ueEqmEffort net)) /
        (deEqmMarginalCost net * totalDeg cs) = 1 := by
    rw [hue_foc, div_self (mul_ne_zero hmc_de_pos.ne' hdeg_pos.ne')]
  have hterm : ∀ k ∈ cs.battleSizes,
      (cs.deg k : ℝ) * invSemiElast (f k) (deEqmEffort net k) /
          invSemiElast (f k) (ueEqmEffort net) =
        ((cs.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
          invSemiElast (net.prodFn k) (ueEqmEffort net)) / deEqmMarginalCost net := by
    intro k hk
    have hfoc_k := deEqmEffort_invSemiElast_foc net hk
    have hh_de_pos : 0 < invSemiElast (f k) (deEqmEffort net k) :=
      @invSemiElast_pos _ (hf k hk) _ (deEqmEffort_pos net hk)
    have hh_ue_pos : 0 < invSemiElast (f k) (ueEqmEffort net) :=
      @invSemiElast_pos _ (hf k hk) _ (ueEqmEffort_pos net)
    have hmc_ne : deEqmMarginalCost net ≠ 0 := hmc_de_pos.ne'
    have hh_de_ne : invSemiElast (f k) (deEqmEffort net k) ≠ 0 := hh_de_pos.ne'
    have hh_ue_ne : invSemiElast (f k) (ueEqmEffort net) ≠ 0 := hh_ue_pos.ne'
    change v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deEqmMarginalCost net =
      invSemiElast (f k) (deEqmEffort net k) at hfoc_k
    rw [div_eq_iff hmc_ne] at hfoc_k
    change (cs.deg k : ℝ) * invSemiElast (f k) (deEqmEffort net k) /
        invSemiElast (f k) (ueEqmEffort net) =
      ((cs.deg k : ℝ) * v k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast (f k) (ueEqmEffort net)) / deEqmMarginalCost net
    field_simp at hfoc_k ⊢
    rw [← hfoc_k]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  change (∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast (net.prodFn k) (ueEqmEffort net)) / deEqmMarginalCost net = totalDeg cs
  rw [div_eq_iff hmc_de_pos.ne', mul_comm, hue_foc]

private lemma two_size_perturbation_sum
    {cs : ConflictStructure ι τ} [IsSemiRegular cs] {m n : ℕ}
    (hm : m ∈ cs.battleSizes) (hn : n ∈ cs.battleSizes) (hmn : m ≠ n) (z ε : ℝ) :
    let xHat : ℕ → ℝ := fun k ↦
      if k = m then z + ε / (cs.deg m : ℝ)
      else if k = n then z - ε / (cs.deg n : ℝ)
      else z
    ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * xHat k = totalDeg cs * z := by
  intro xHat
  have hdm_ne : (cs.deg m : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hm)).ne'
  have hdn_ne : (cs.deg n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hn)).ne'
  have hsplit1 := Finset.add_sum_erase cs.battleSizes
    (fun k ↦ (cs.deg k : ℝ) * xHat k) hm
  have hn_er : n ∈ cs.battleSizes.erase m := Finset.mem_erase.mpr ⟨hmn.symm, hn⟩
  have hsplit2 := Finset.add_sum_erase (cs.battleSizes.erase m)
    (fun k ↦ (cs.deg k : ℝ) * xHat k) hn_er
  have hdeg1 := Finset.add_sum_erase cs.battleSizes (fun k ↦ (cs.deg k : ℝ)) hm
  have hdeg2 := Finset.add_sum_erase (cs.battleSizes.erase m) (fun k ↦ (cs.deg k : ℝ)) hn_er
  have hrest : ∑ k ∈ (cs.battleSizes.erase m).erase n, (cs.deg k : ℝ) * xHat k =
      ∑ k ∈ (cs.battleSizes.erase m).erase n, (cs.deg k : ℝ) * z := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
    have hkm : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [xHat, hkm, hkn, ↓reduceIte]
  have hxm : xHat m = z + ε / (cs.deg m : ℝ) := by simp [xHat]
  have hxn : xHat n = z - ε / (cs.deg n : ℝ) := by simp [xHat, hmn.symm]
  rw [← hsplit1, ← hsplit2, hxm, hxn, hrest, ← Finset.sum_mul, totalDeg_apply, ← hdeg1, ← hdeg2]
  field_simp
  ring

private lemma sum_deg_ratio_invSemiElast_eq_totalDeg_of_pos
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {xHat : ℕ → ℝ}
    (hxHat_pos : ∀ k ∈ cs.battleSizes, 0 < xHat k) {z : ℝ}
    (hxHat_sum : ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * xHat k = totalDeg cs * z) :
    (∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * invSemiElast (f k) (xHat k) /
      invSemiElast (f k) z) = totalDeg cs := by
  let net₀ : SemiSymmetricNetwork ι τ := ⟨cs, f, fun _ ↦ 1, C⟩
  have : IsWeakSemiSymmetricNetwork net₀ := ⟨hsemi, hf, fun _ _ ↦ zero_lt_one, hC⟩
  let vHat := realizePrizes net₀ xHat
  let netHat : SemiSymmetricNetwork ι τ := ⟨cs, f, vHat, C⟩
  have hvHat_pos : ∀ k ∈ cs.battleSizes, 0 < vHat k :=
    realizePrizes_pos net₀ (xHat := xHat) hxHat_pos
  have : IsWeakSemiSymmetricNetwork netHat := ⟨hsemi, hf, hvHat_pos, hC⟩
  have hde_eq : ∀ ⦃k : ℕ⦄, k ∈ cs.battleSizes → deEqmEffort netHat k = xHat k :=
    deEqmEffort_with_realizePrizes net₀ (xHat := xHat) hxHat_pos
  have hde_tot : deEqmTotalEffort netHat = totalDeg cs * z := by
    rw [deEqmTotalEffort_eq netHat,
      Finset.sum_congr rfl fun k hk ↦ by rw [hde_eq hk], hxHat_sum]
  have hue_tot : ueEqmTotalEffort netHat = totalDeg cs * z := by
    rw [← hneut.deEqmTotalEffort_eq_ueEqmTotalEffort hf hvHat_pos, hde_tot]
  have hue_eq : ueEqmEffort netHat = z := by
    rw [ueEqmTotalEffort_apply] at hue_tot
    exact mul_left_cancel₀ (totalDeg_pos cs).ne' hue_tot
  have hkey := sum_deg_ratio_invSemiElast_eq_totalDeg hf hneut hvHat_pos
  change (∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * invSemiElast (f k) (deEqmEffort netHat k) /
    invSemiElast (f k) (ueEqmEffort netHat)) = totalDeg cs at hkey
  exact (Finset.sum_congr rfl fun k hk ↦ by rw [hde_eq hk, hue_eq]).symm.trans hkey

private lemma two_size_invSemiElast_balance
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsWeakContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {m n : ℕ} (hm : m ∈ cs.battleSizes) (hn : n ∈ cs.battleSizes)
    (hmn : m ≠ n) {z ε : ℝ}
    (hzm : 0 < z + ε / (cs.deg m : ℝ)) (hzn : 0 < z - ε / (cs.deg n : ℝ)) :
    (cs.deg m : ℝ) * invSemiElast (f m) (z + ε / (cs.deg m : ℝ)) / invSemiElast (f m) z +
      (cs.deg n : ℝ) * invSemiElast (f n) (z - ε / (cs.deg n : ℝ)) / invSemiElast (f n) z =
      (cs.deg m : ℝ) + (cs.deg n : ℝ) := by
  have hdm_pos : (0 : ℝ) < (cs.deg m : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hm)
  have hdn_pos : (0 : ℝ) < (cs.deg n : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hn)
  have hz_pos : 0 < z := by
    have h1 : 0 < (cs.deg m : ℝ) * z + ε := by
      have := mul_pos hdm_pos hzm
      rwa [mul_add, mul_div_cancel₀ _ hdm_pos.ne'] at this
    have h2 : 0 < (cs.deg n : ℝ) * z - ε := by
      have := mul_pos hdn_pos hzn
      rwa [mul_sub, mul_div_cancel₀ _ hdn_pos.ne'] at this
    exact pos_of_mul_pos_right (by linarith : 0 < ((cs.deg m : ℝ) + (cs.deg n : ℝ)) * z)
      (by positivity)
  let xHat : ℕ → ℝ := fun k ↦
    if k = m then z + ε / (cs.deg m : ℝ)
    else if k = n then z - ε / (cs.deg n : ℝ)
    else z
  have hxHat_pos : ∀ k ∈ cs.battleSizes, 0 < xHat k := by
    intro k _
    simp only [xHat]
    split_ifs
    · exact hzm
    · exact hzn
    · exact hz_pos
  have hkey := sum_deg_ratio_invSemiElast_eq_totalDeg_of_pos hf hneut hxHat_pos
    (two_size_perturbation_sum hm hn hmn z ε)
  have hsplit1 := Finset.add_sum_erase cs.battleSizes
    (fun k ↦ (cs.deg k : ℝ) * invSemiElast (f k) (xHat k) / invSemiElast (f k) z) hm
  have hn_er : n ∈ cs.battleSizes.erase m := Finset.mem_erase.mpr ⟨hmn.symm, hn⟩
  have hsplit2 := Finset.add_sum_erase (cs.battleSizes.erase m)
    (fun k ↦ (cs.deg k : ℝ) * invSemiElast (f k) (xHat k) / invSemiElast (f k) z) hn_er
  have hdeg1 := Finset.add_sum_erase cs.battleSizes (fun k ↦ (cs.deg k : ℝ)) hm
  have hdeg2 := Finset.add_sum_erase (cs.battleSizes.erase m) (fun k ↦ (cs.deg k : ℝ)) hn_er
  have hrest : ∑ k ∈ (cs.battleSizes.erase m).erase n,
      (cs.deg k : ℝ) * invSemiElast (f k) (xHat k) / invSemiElast (f k) z =
      ∑ k ∈ (cs.battleSizes.erase m).erase n, (cs.deg k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
    have hkm : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_mem : k ∈ cs.battleSizes := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hxk : xHat k = z := by simp only [xHat, hkm, hkn, ↓reduceIte]
    rw [hxk]
    have hh_ne : invSemiElast (f k) z ≠ 0 := (@invSemiElast_pos _ (hf k hk_mem) _ hz_pos).ne'
    exact mul_div_cancel_right₀ _ hh_ne
  have hxm : xHat m = z + ε / (cs.deg m : ℝ) := by simp [xHat]
  have hxn : xHat n = z - ε / (cs.deg n : ℝ) := by simp [xHat, hmn.symm]
  rw [← hsplit1, ← hsplit2, hxm, hxn, hrest, totalDeg_apply, ← hdeg1, ← hdeg2] at hkey
  simp only [← add_assoc] at hkey
  exact add_right_cancel hkey

private lemma invSemiElast_proportional_of_neutral
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) {m n : ℕ} (hm : m ∈ cs.battleSizes) (hn : n ∈ cs.battleSizes)
    (hmn : m ≠ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃z : ℝ⦄, 0 < z → invSemiElast (f m) z = c * invSemiElast (f n) z := by
  have hfm := (hf m hm).toIsWeakContestProdFn
  have hfn := (hf n hn).toIsWeakContestProdFn
  have hdm_pos : (0 : ℝ) < (cs.deg m : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hm)
  have hdn_pos : (0 : ℝ) < (cs.deg n : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hn)
  have hlog_deriv : ∀ ⦃z : ℝ⦄, 0 < z →
      deriv (invSemiElast (f m)) z / invSemiElast (f m) z =
        deriv (invSemiElast (f n)) z / invSemiElast (f n) z := by
    intro z hz
    set δ := min (cs.deg m : ℝ) (cs.deg n : ℝ) * z
    have hδ_pos : 0 < δ := mul_pos (lt_min hdm_pos hdn_pos) hz
    have hquot_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (1 / invSemiElast (f m) z) *
            ((invSemiElast (f m) (z + ε / (cs.deg m : ℝ)) - invSemiElast (f m) z) /
              (ε / (cs.deg m : ℝ))) =
          (1 / invSemiElast (f n) z) *
            ((invSemiElast (f n) z - invSemiElast (f n) (z - ε / (cs.deg n : ℝ))) /
              (ε / (cs.deg n : ℝ))) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε hε_pos hε_lt
      have hε_gt0 : 0 < ε := Set.mem_Ioi.mp hε_pos
      have hε_ltδ : ε < δ := Set.mem_Iio.mp hε_lt
      have hzm : 0 < z + ε / (cs.deg m : ℝ) := add_pos hz (div_pos hε_gt0 hdm_pos)
      have hzn : 0 < z - ε / (cs.deg n : ℝ) := by
        rw [sub_pos, div_lt_iff₀ hdn_pos]
        have hle : ε < (cs.deg n : ℝ) * z :=
          lt_of_lt_of_le hε_ltδ (mul_le_mul_of_nonneg_right (min_le_right _ _) hz.le)
        linarith
      have hbal := two_size_invSemiElast_balance
        (fun k hk ↦ (hf k hk).toIsWeakContestProdFn) hneut hm hn hmn hzm hzn
      have hhm_ne : invSemiElast (f m) z ≠ 0 := (@invSemiElast_pos _ hfm _ hz).ne'
      have hhn_ne : invSemiElast (f n) z ≠ 0 := (@invSemiElast_pos _ hfn _ hz).ne'
      have hε_ne : ε ≠ 0 := hε_gt0.ne'
      have hdm_ne : (cs.deg m : ℝ) ≠ 0 := hdm_pos.ne'
      have hdn_ne : (cs.deg n : ℝ) ≠ 0 := hdn_pos.ne'
      field_simp at hbal ⊢
      linarith
    have hm_diff : HasDerivAt (invSemiElast (f m)) (deriv (invSemiElast (f m)) z) z :=
      (@differentiableAt_invSemiElast _ (hf m hm) _ hz).hasDerivAt
    have hn_diff : HasDerivAt (invSemiElast (f n)) (deriv (invSemiElast (f n)) z) z :=
      (@differentiableAt_invSemiElast _ (hf n hn) _ hz).hasDerivAt
    have hstep_m : Filter.Tendsto (fun ε : ℝ ↦ z + ε / (cs.deg m : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin z {z}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun ε : ℝ ↦ z + ε / (cs.deg m : ℝ)) 0 :=
          continuousAt_const.add (continuousAt_id.div_const _)
        simpa [zero_div, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos' : 0 < ε / (cs.deg m : ℝ) := div_pos (Set.mem_Ioi.mp hε) hdm_pos
        linarith
    have hstep_n : Filter.Tendsto (fun ε : ℝ ↦ z - ε / (cs.deg n : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin z {z}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun ε : ℝ ↦ z - ε / (cs.deg n : ℝ)) 0 :=
          continuousAt_const.sub (continuousAt_id.div_const _)
        simpa [zero_div, sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos' : 0 < ε / (cs.deg n : ℝ) := div_pos (Set.mem_Ioi.mp hε) hdn_pos
        linarith
    have hlhs_t : Filter.Tendsto
        (fun ε : ℝ ↦ (1 / invSemiElast (f m) z) *
          ((invSemiElast (f m) (z + ε / (cs.deg m : ℝ)) - invSemiElast (f m) z) /
            (ε / (cs.deg m : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / invSemiElast (f m) z) * deriv (invSemiElast (f m)) z)) := by
      refine Filter.Tendsto.const_mul _ ?_
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hm_diff).comp hstep_m
      refine hsl.congr fun ε ↦ ?_
      simp [slope_def_field]
    have hrhs_t : Filter.Tendsto
        (fun ε : ℝ ↦ (1 / invSemiElast (f n) z) *
          ((invSemiElast (f n) z - invSemiElast (f n) (z - ε / (cs.deg n : ℝ))) /
            (ε / (cs.deg n : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / invSemiElast (f n) z) * deriv (invSemiElast (f n)) z)) := by
      refine Filter.Tendsto.const_mul _ ?_
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hn_diff).comp hstep_n
      refine hsl.congr fun ε ↦ ?_
      simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left]
      ring
    have heq := tendsto_nhds_unique (hlhs_t.congr' hquot_ev) hrhs_t
    simpa only [one_div, inv_mul_eq_div] using heq
  have hconst : ∀ ⦃z : ℝ⦄, 0 < z →
      invSemiElast (f m) z / invSemiElast (f n) z =
        invSemiElast (f m) 1 / invSemiElast (f n) 1 := by
    intro z hz
    refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := fun x ↦ invSemiElast (f m) x / invSemiElast (f n) x) ?_ ?_
      (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr zero_lt_one)
    · intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      exact ((@differentiableAt_invSemiElast _ (hf m hm) _ hx_pos).div
        (@differentiableAt_invSemiElast _ (hf n hn) _ hx_pos)
        (@invSemiElast_pos _ hfn _ hx_pos).ne').differentiableWithinAt
    · intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      have hdm := (@differentiableAt_invSemiElast _ (hf m hm) _ hx_pos).hasDerivAt
      have hdn := (@differentiableAt_invSemiElast _ (hf n hn) _ hx_pos).hasDerivAt
      have hhn_ne : invSemiElast (f n) x ≠ 0 := (@invSemiElast_pos _ hfn _ hx_pos).ne'
      have hhh_ne : invSemiElast (f m) x ≠ 0 := (@invSemiElast_pos _ hfm _ hx_pos).ne'
      have hdiv := hdm.div hdn hhn_ne
      change deriv (invSemiElast (f m) / invSemiElast (f n)) x = 0
      rw [hdiv.deriv]
      have hld := hlog_deriv hx_pos
      field_simp at hld ⊢
      nlinarith
  set c := invSemiElast (f m) 1 / invSemiElast (f n) 1
  have hc_pos : 0 < c :=
    div_pos (@invSemiElast_pos _ hfm _ zero_lt_one) (@invSemiElast_pos _ hfn _ zero_lt_one)
  refine ⟨c, hc_pos, fun z hz ↦ ?_⟩
  have hhn_ne : invSemiElast (f n) z ≠ 0 := (@invSemiElast_pos _ hfn _ hz).ne'
  have hc_eq := hconst hz
  rw [div_eq_iff hhn_ne] at hc_eq
  exact hc_eq

/-- **Footnote 10** (`\label{sec:neutrality}`, p. 10): a contest production function $f$ whose
inverse semi-elasticity $h(x) = f(x) / f'(x)$ is linear ($h(x) = \frac{1}{r} x$ for $x > 0$ with
$r > 0$) has the Tullock power form $f(x) = f(1) x^r$ on $[0, \infty)$ with $f(1) > 0$ and
$r \le 1$. -/
theorem eq_tullockProdFn_of_invSemiElast_linear {f : ℝ → ℝ} [hf : IsContestProdFn f]
    {r : ℝ} (hr : 0 < r)
    (hlin : ∀ ⦃x : ℝ⦄, 0 < x → invSemiElast f x = (1 / r) * x) :
    0 < f 1 ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f x = f 1 * x ^ r := by
  have hode_const : ∀ ⦃x : ℝ⦄, 0 < x → f x * x ^ (-r) = f 1 * (1 : ℝ) ^ (-r) := by
    intro x hx
    refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := fun y ↦ f y * y ^ (-r)) ?_ ?_
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr zero_lt_one)
    · intro y hy
      have hy_pos : 0 < y := Set.mem_Ioi.mp hy
      exact (hf.differentiableAt_pos hy_pos |>.mul
        (Real.differentiableAt_rpow_const_of_ne (-r) hy_pos.ne')).differentiableWithinAt
    · intro y hy
      have hy_pos : 0 < y := Set.mem_Ioi.mp hy
      have hdy := (hf.differentiableAt_pos hy_pos).hasDerivAt
      have hrp := Real.hasDerivAt_rpow_const (p := -r) (Or.inl hy_pos.ne')
      change deriv (f * fun x ↦ x ^ (-r)) y = 0
      rw [(hdy.mul hrp).deriv]
      have hlin_y := hlin hy_pos
      rw [invSemiElast_apply] at hlin_y
      have hfp_ne : deriv f y ≠ 0 := (hf.deriv_pos hy_pos).ne'
      have hr_ne : r ≠ 0 := hr.ne'
      rw [div_eq_iff hfp_ne] at hlin_y
      have hpow_rel : y * y ^ (-r - 1) = y ^ (-r) := by
        calc
          y * y ^ (-r - 1) = y ^ (1 : ℝ) * y ^ (-r - 1) := by rw [Real.rpow_one]
          _ = y ^ (1 + (-r - 1)) := (Real.rpow_add hy_pos 1 (-r - 1)).symm
          _ = y ^ (-r) := by ring_nf
      have hzero : y * deriv f y - r * f y = 0 := by
        field_simp at hlin_y
        linarith
      calc
        deriv f y * y ^ (-r) + f y * (-r * y ^ (-r - 1)) =
            (y * deriv f y - r * f y) * y ^ (-r - 1) := by
              rw [← hpow_rel]; ring
        _ = 0 := by rw [hzero, zero_mul]
  set A := f 1
  have hA_pos : 0 < A := @pos_of_pos_of_isWeakContestProdFn _ hf.toIsWeakContestProdFn _ zero_lt_one
  have hpow_pos : ∀ ⦃x : ℝ⦄, 0 < x → f x = A * x ^ r := by
    intro x hx
    have hc := hode_const hx
    rw [Real.one_rpow, mul_one] at hc
    have hmul : (f x * x ^ (-r)) * x ^ r = A * x ^ r := by rw [hc]
    rwa [mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  have hpow_nonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → f x = A * x ^ r := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hf.map_zero, Real.zero_rpow hr.ne', mul_zero]
    · exact hpow_pos hx_pos
  have hr_le1 : r ≤ 1 := by
    have hev : f =ᶠ[nhds 1] fun x : ℝ ↦ A * x ^ r := by
      filter_upwards [lt_mem_nhds zero_lt_one] with x hx
      exact hpow_pos hx
    have hderiv_ev : deriv f =ᶠ[nhds 1] fun x : ℝ ↦ A * r * x ^ (r - 1) := by
      filter_upwards [lt_mem_nhds zero_lt_one] with x hx
      have hev_x : f =ᶠ[nhds x] fun y : ℝ ↦ A * y ^ r := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact hpow_pos hy
      rw [hev_x.deriv_eq]
      have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).const_mul A
      rw [hd.deriv]
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ A * r * x ^ (r - 1))
        (A * r * ((r - 1) * (1 : ℝ) ^ (r - 1 - 1))) 1 :=
      (Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl one_ne_zero)).const_mul (A * r)
    have h2_eq : deriv (deriv f) 1 = A * r * (r - 1) := by
      rw [hderiv_ev.deriv_eq, hd2.deriv, Real.one_rpow, mul_one]
    have hnonpos := hf.deriv_deriv_nonpos zero_lt_one
    rw [h2_eq] at hnonpos
    have hAr_pos : 0 < A * r := mul_pos hA_pos hr
    nlinarith
  exact ⟨hA_pos, hr_le1, hpow_nonneg⟩

/-- **Footnote 10** (`\label{sec:neutrality}`, p. 10): a contest production function $f$ has
linear inverse semi-elasticity $h(x) = c x$ on $(0, \infty)$ for some $c > 0$ if and only if $f$
has the Tullock power form $f(x) = A x^r$ on $[0, \infty)$ with $A > 0$ and $r \in (0, 1]$. -/
theorem invSemiElast_linear_iff_tullock {f : ℝ → ℝ} [hf : IsContestProdFn f] :
    (∃ c : ℝ, 0 < c ∧ ∀ ⦃x : ℝ⦄, 0 < x → invSemiElast f x = c * x) ↔
      ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f x = A * x ^ r := by
  constructor
  · rintro ⟨c, hc, hlin⟩
    have hr : 0 < 1 / c := div_pos zero_lt_one hc
    have hlin' : ∀ ⦃x : ℝ⦄, 0 < x → invSemiElast f x = (1 / (1 / c)) * x := by
      intro x hx
      rw [one_div_one_div]
      exact hlin hx
    obtain ⟨hA, hr1, heq⟩ := eq_tullockProdFn_of_invSemiElast_linear hr hlin'
    exact ⟨f 1, 1 / c, hA, hr, hr1, heq⟩
  · rintro ⟨A, r, hA, hr0, _, heq⟩
    refine ⟨1 / r, div_pos zero_lt_one hr0, fun x hx ↦ ?_⟩
    rw [invSemiElast_eq_of_eqOn_Ici_tullock hA hr0 heq hx, one_div_mul_eq_div]

/-- **Theorem 2**: Suppose that the collection
$\mathcal{H}(\mathcal{N}, \mathcal{T}, \bm{\Gamma}, (f_k)_{k \in \mathcal{K}}, C)$ is effort
neutral and at least two distinct battle sizes are realized (`2 ≤ cs.battleSizes.card`). Then
for every $k \in \mathcal{K}$, the contest production function $f_k$ has the Tullock power form
$f_k(x) = A_k x^{r_k}$ on $[0, \infty)$ for some $A_k > 0$ and $r_k \in (0, 1]$. -/
theorem eq_tullockProdFn_of_isEffortNeutral
    {cs : ConflictStructure ι τ} [hsemi : IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsContestProdFn (f k)) {C : ℝ → ℝ} [hC : IsCostFn C]
    (hneut : IsEffortNeutral cs f C) (hcard : 2 ≤ cs.battleSizes.card) :
    ∀ k ∈ cs.battleSizes,
      ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = A * x ^ r := by
  intro m hm
  have h1 : 1 < cs.battleSizes.card := lt_of_lt_of_le (by decide) hcard
  obtain ⟨n, hn, hnm⟩ := Finset.exists_mem_ne h1 m
  have hmn : m ≠ n := hnm.symm
  have hdm_pos : (0 : ℝ) < (cs.deg m : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hm)
  have hdn_pos : (0 : ℝ) < (cs.deg n : ℝ) := Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hn)
  obtain ⟨c, hc_pos, hprop⟩ := invSemiElast_proportional_of_neutral hf hneut hm hn hmn
  have hfm := (hf m hm).toIsWeakContestProdFn
  have hfn := (hf n hn).toIsWeakContestProdFn
  have hmid : ∀ ⦃zm zn : ℝ⦄, 0 < zm → 0 < zn →
      ((cs.deg m : ℝ) + (cs.deg n : ℝ)) *
          invSemiElast (f m)
            (((cs.deg m : ℝ) * zm + (cs.deg n : ℝ) * zn) / ((cs.deg m : ℝ) + (cs.deg n : ℝ))) =
        (cs.deg m : ℝ) * invSemiElast (f m) zm + (cs.deg n : ℝ) * invSemiElast (f m) zn := by
    intro zm zn hzm hzn
    have hdsum_pos : 0 < (cs.deg m : ℝ) + (cs.deg n : ℝ) := add_pos hdm_pos hdn_pos
    set z := ((cs.deg m : ℝ) * zm + (cs.deg n : ℝ) * zn) / ((cs.deg m : ℝ) + (cs.deg n : ℝ))
    have hz_pos : 0 < z := div_pos (add_pos (mul_pos hdm_pos hzm) (mul_pos hdn_pos hzn)) hdsum_pos
    set ε := (cs.deg m : ℝ) * (zm - z)
    have hdm_ne : (cs.deg m : ℝ) ≠ 0 := hdm_pos.ne'
    have hdn_ne : (cs.deg n : ℝ) ≠ 0 := hdn_pos.ne'
    have hdsum_ne : (cs.deg m : ℝ) + (cs.deg n : ℝ) ≠ 0 := hdsum_pos.ne'
    have hzm_eq : z + ε / (cs.deg m : ℝ) = zm := by
      dsimp only [ε]; field_simp; ring
    have hzn_eq : z - ε / (cs.deg n : ℝ) = zn := by
      dsimp only [ε, z]; field_simp; ring
    have hbal := two_size_invSemiElast_balance
      (fun k hk ↦ (hf k hk).toIsWeakContestProdFn) hneut hm hn hmn
      (by rw [hzm_eq]; exact hzm) (by rw [hzn_eq]; exact hzn)
    rw [hzm_eq, hzn_eq] at hbal
    have hfn_zn : invSemiElast (f n) zn = invSemiElast (f m) zn / c := by
      rw [hprop hzn, mul_div_cancel_left₀ _ hc_pos.ne']
    have hfn_z : invSemiElast (f n) z = invSemiElast (f m) z / c := by
      rw [hprop hz_pos, mul_div_cancel_left₀ _ hc_pos.ne']
    rw [hfn_zn, hfn_z] at hbal
    have hhm_ne : invSemiElast (f m) z ≠ 0 := (@invSemiElast_pos _ hfm _ hz_pos).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp at hbal ⊢
    nlinarith
  obtain ⟨rm, hrm_pos, hhm_lin⟩ := eq_inv_mul_of_weighted_mid_eq hdm_pos hdn_pos
    (@continuousOn_invSemiElast _ hfm) (@invSemiElast_pos _ hfm)
    (@tendsto_invSemiElast_nhdsWithin_zero _ hfm) hmid
  obtain ⟨hAm_pos, hrm_le1, hpow_nonneg⟩ :=
    eq_tullockProdFn_of_invSemiElast_linear (hf := hf m hm) hrm_pos hhm_lin
  exact ⟨f m 1, rm, hAm_pos, hrm_pos, hrm_le1, hpow_nonneg⟩

/-- Combined necessary and sufficient characterization of effort neutrality: when at least two
distinct battle
sizes are realized, a collection $\mathcal{H}$ is effort neutral if and only if each $f_k(x)$ has
the Tullock power form $A_k x^{r_k}$ on $[0, \infty)$ with $A_k > 0$ and $r_k \in (0, 1]$. -/
theorem isEffortNeutral_iff_tullock
    {cs : ConflictStructure ι τ} [IsSemiRegular cs] {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ cs.battleSizes, IsContestProdFn (f k)) {C : ℝ → ℝ} [IsCostFn C]
    (hcard : 2 ≤ cs.battleSizes.card) :
    IsEffortNeutral cs f C ↔
      ∀ k ∈ cs.battleSizes,
        ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = A * x ^ r :=
  ⟨fun hneut ↦ eq_tullockProdFn_of_isEffortNeutral hf hneut hcard, isEffortNeutral_of_tullock⟩

end TullockNecessity

section ErrataCounterexamples

/-- A minimal two-player, single-battle conflict structure ($\mathcal{N} = \{0, 1\}$,
$\mathcal{T} = \{0\}$, $\mathcal{K} = \{2\}$, $|\mathcal{K}| = 1$) satisfying all standing
assumptions of Section 2. -/
def singleBattleConflict : ConflictStructure (Fin 2) (Fin 1) where
  participates _ _ := true

/-- Definitional equality for `singleBattleConflict`. -/
theorem singleBattleConflict_def :
    singleBattleConflict = ⟨fun _ _ ↦ true⟩ :=
  rfl

/-- Evaluation lemma for `singleBattleConflict.participates`. -/
@[simp, grind =]
theorem singleBattleConflict_participates_apply {i : Fin 2} {t : Fin 1} :
    singleBattleConflict.participates i t = true :=
  rfl

/-- `singleBattleConflict` is semi-regular with `battleSizes = {2}` (card `1`). -/
theorem isSemiRegular_singleBattleConflict : IsSemiRegular singleBattleConflict where
  two_le_card_players := by decide
  one_le_card_battles := by decide
  two_le_battleSize := by decide
  one_le_playerBattleCount := by decide
  playerSizeCount_const i j _ := by fin_cases i <;> fin_cases j <;> rfl

instance : IsSemiRegular singleBattleConflict :=
  isSemiRegular_singleBattleConflict

/-- Counterexample 1 to the unguarded statement of Theorem 2:
on `singleBattleConflict` (where $|\mathcal{K}| = 1$), the non-Tullock production function
$f_1(x) = \frac{x}{x + 1}$ generates an effort-neutral collection. -/
theorem isEffortNeutral_singleBattleConflict_prodFn1 :
    IsEffortNeutral singleBattleConflict (fun _ ↦ prodFn1) quadCost := by
  intro v hv i
  have hvalid : ∀ k ∈ singleBattleConflict.battleSizes, IsWeakContestProdFn prodFn1 :=
    fun _ _ ↦ (isContestProdFn_prodFn1).toIsWeakContestProdFn
  let net : SemiSymmetricNetwork (Fin 2) (Fin 1) :=
    ⟨singleBattleConflict, fun _ ↦ prodFn1, v, quadCost⟩
  have : IsWeakSemiSymmetricNetwork net :=
    ⟨isSemiRegular_singleBattleConflict, hvalid, hv, isCostFn_quadCost⟩
  have hsizes : singleBattleConflict.battleSizes = {2} := by decide
  have hdeg2 : singleBattleConflict.deg 2 = 1 := by decide
  have hk2_mem : (2 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    change (2 : ℕ) ∈ singleBattleConflict.battleSizes
    rw [hsizes]
    exact Finset.mem_singleton_self 2
  have htotDeg : totalDeg singleBattleConflict = 1 := by
    rw [totalDeg_apply, hsizes, Finset.sum_singleton, hdeg2]
    norm_num
  have hde_tot : deEqmTotalEffort net = deEqmEffort net 2 := by
    rw [deEqmTotalEffort_eq net, hsizes, Finset.sum_singleton, hdeg2]
    norm_num
  have hde_foc := deEqmEffort_invSemiElast_foc net (k := 2) hk2_mem
  rw [deEqmMarginalCost_apply, hde_tot, show net.cost = quadCost from rfl, deriv_quadCost]
    at hde_foc
  have hue_foc := ueEqmEffort_invSemiElast_foc net
  rw [ueEqmMarginalCost_apply, ueEqmTotalEffort_apply, htotDeg, hsizes,
    Finset.sum_singleton, hdeg2, show net.cost = quadCost from rfl, deriv_quadCost] at hue_foc
  have hquarter : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
  have hquarter' : ((2 - 1) / (2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [hquarter] at hde_foc hue_foc
  change v 2 * (1 / 4) / deEqmEffort net 2 = invSemiElast prodFn1 (deEqmEffort net 2) at hde_foc
  simp only [Nat.cast_one, one_mul, mul_one] at hue_foc
  change v 2 * (1 / 4) / invSemiElast prodFn1 (ueEqmEffort net) = ueEqmEffort net at hue_foc
  have hde_pos : 0 < deEqmEffort net 2 := deEqmEffort_pos net (k := 2) hk2_mem
  have hue_pos : 0 < ueEqmEffort net := ueEqmEffort_pos net
  have hh_de_pos : 0 < invSemiElast prodFn1 (deEqmEffort net 2) :=
    @invSemiElast_pos _ (isContestProdFn_prodFn1).toIsWeakContestProdFn _ hde_pos
  have hh_ue_pos : 0 < invSemiElast prodFn1 (ueEqmEffort net) :=
    @invSemiElast_pos _ (isContestProdFn_prodFn1).toIsWeakContestProdFn _ hue_pos
  have hde_foc' : v 2 * (1 / 4) / invSemiElast prodFn1 (deEqmEffort net 2) = deEqmEffort net 2 := by
    rw [div_eq_iff hh_de_pos.ne']
    rw [div_eq_iff hde_pos.ne'] at hde_foc
    linarith
  have heq : deEqmEffort net 2 = ueEqmEffort net := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh_lt : invSemiElast prodFn1 (deEqmEffort net 2) <
          invSemiElast prodFn1 (ueEqmEffort net) :=
        (@strictMonoOn_invSemiElast _ (isContestProdFn_prodFn1).toIsWeakContestProdFn)
          (Set.mem_Ioi.mpr hde_pos) (Set.mem_Ioi.mpr hue_pos) hlt
      have hv2_pos : 0 < v 2 := hv 2 (by simp [hsizes])
      have hdiv_gt : v 2 * ((2 - 1) / (2 : ℝ) ^ 2) / invSemiElast prodFn1 (ueEqmEffort net) <
          v 2 * ((2 - 1) / (2 : ℝ) ^ 2) / invSemiElast prodFn1 (deEqmEffort net 2) :=
        div_lt_div_of_pos_left (mul_pos hv2_pos (by norm_num)) hh_de_pos hh_lt
      rw [hquarter'] at hdiv_gt
      linarith
    · have hh_lt : invSemiElast prodFn1 (ueEqmEffort net) <
          invSemiElast prodFn1 (deEqmEffort net 2) :=
        (@strictMonoOn_invSemiElast _ (isContestProdFn_prodFn1).toIsWeakContestProdFn)
          (Set.mem_Ioi.mpr hue_pos) (Set.mem_Ioi.mpr hde_pos) hgt
      have hv2_pos : 0 < v 2 := hv 2 (by simp [hsizes])
      have hdiv_gt : v 2 * ((2 - 1) / (2 : ℝ) ^ 2) / invSemiElast prodFn1 (deEqmEffort net 2) <
          v 2 * ((2 - 1) / (2 : ℝ) ^ 2) / invSemiElast prodFn1 (ueEqmEffort net) :=
        div_lt_div_of_pos_left (mul_pos hv2_pos (by norm_num)) hh_ue_pos hh_lt
      rw [hquarter'] at hdiv_gt
      linarith
  have := isSemiRegular_singleBattleConflict
  change deTotalEffort net.toConflictStructure (deEqmProfile net) i =
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure (ueEqmProfile net)) i
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply, hde_tot, heq]
  change ueEqmEffort net = totalDeg singleBattleConflict * ueEqmEffort net
  rw [htotDeg, one_mul]

/-- Witness that $f_1(x) = \frac{x}{x + 1}$ is not of the Tullock power form $A x^r$ on
$[0, \infty)$. -/
theorem not_exists_tullock_prodFn1 :
    ¬ ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → prodFn1 x = A * x ^ r := by
  rintro ⟨A, r, hA, hr0, _, heq⟩
  have h1 := heq zero_le_one
  have h2 := heq (by norm_num : (0 : ℝ) ≤ 2)
  have h4 := heq (by norm_num : (0 : ℝ) ≤ 4)
  rw [Real.one_rpow, mul_one, prodFn1_apply] at h1
  rw [prodFn1_apply] at h2
  rw [prodFn1_apply] at h4
  have h4_pow : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hA_eq : A = 1 / 2 := by linarith
  have h2r : (2 : ℝ) ^ r = 4 / 3 := by
    rw [hA_eq] at h2; linarith
  rw [hA_eq, h4_pow, h2r] at h4
  norm_num at h4

/-- Explicit refutation of Theorem 2 without the side condition
`2 ≤ cs.battleSizes.card`: on `singleBattleConflict` with `f _ = prodFn1` and `C = quadCost`,
all standing hypotheses and effort neutrality hold, yet `f 2 = prodFn1` is not of Tullock form. -/
theorem not_thm_neutrality_tullock_without_two_battleSizes :
    ¬ (∀ (cs : ConflictStructure (Fin 2) (Fin 1)) [IsSemiRegular cs]
      (f : ℕ → ℝ → ℝ), (∀ k ∈ cs.battleSizes, IsContestProdFn (f k)) →
      ∀ (C : ℝ → ℝ) [IsCostFn C], IsEffortNeutral cs f C →
      ∀ k ∈ cs.battleSizes,
        ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = A * x ^ r) := by
  intro hall
  have hk2 : (2 : ℕ) ∈ singleBattleConflict.battleSizes := by decide
  exact not_exists_tullock_prodFn1
    (hall singleBattleConflict (fun _ ↦ prodFn1) (fun _ _ ↦ isContestProdFn_prodFn1)
      quadCost isEffortNeutral_singleBattleConflict_prodFn1 2 hk2)

/-- Counterexample 2 to the literal $A_k = 1$ normalization in Theorem 2: on `triangleConflict`
($|\mathcal{K}| = 2$), the scaled
Tullock function $f_2(x) = 2 x^{1/2}$ yields an effort-neutral collection with $f_2(1) = 2 \ne 1$.
-/
theorem isEffortNeutral_triangleConflict_prodFn2 :
    IsEffortNeutral triangleConflict (fun _ ↦ prodFn2) quadCost ∧ prodFn2 1 ≠ 1 := by
  refine ⟨isEffortNeutral_of_tullock fun k _ ↦ ⟨2, 1 / 2, by norm_num, by norm_num,
    by norm_num, fun x _ ↦ by rw [prodFn2_apply]⟩, ?_⟩
  rw [prodFn2_apply, Real.one_rpow]
  norm_num

/-- Explicit refutation of the unit-scale formula $f_k(x) = x^{r_k}$ for `prodFn2`: no
exponent $r \in \mathbb{R}$ satisfies $f_2(x) = x^r$ on $[0, \infty)$ (since $f_2(1) = 2 \ne 1$).
-/
theorem not_exists_unit_tullock_prodFn2 :
    ¬ ∃ r : ℝ, ∀ ⦃x : ℝ⦄, 0 ≤ x → prodFn2 x = x ^ r := by
  rintro ⟨r, heq⟩
  have h1 := heq zero_le_one
  rw [prodFn2_apply, Real.one_rpow] at h1
  norm_num at h1

/-- Explicit refutation of the unit-scale conclusion $f_k(x) = x^{r_k}$ in Theorem 2: on
`triangleConflict` (where `2 ≤ cs.battleSizes.card`),
`f _ = prodFn2` and `C = quadCost` satisfy every hypothesis including effort neutrality, yet
$f_2(x) = 2 x^{1/2}$ cannot be written as $x^r$ on $[0, \infty)$. -/
theorem not_thm_neutrality_unit_tullock :
    ¬ (∀ (cs : ConflictStructure (Fin 3) (Fin 4)) [IsSemiRegular cs]
      (f : ℕ → ℝ → ℝ), (∀ k ∈ cs.battleSizes, IsContestProdFn (f k)) →
      ∀ (C : ℝ → ℝ) [IsCostFn C], IsEffortNeutral cs f C →
      2 ≤ cs.battleSizes.card →
      ∀ k ∈ cs.battleSizes,
        ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → f k x = x ^ r) := by
  intro hall
  have hcard : 2 ≤ triangleConflict.battleSizes.card := by decide
  have hk2 : (2 : ℕ) ∈ triangleConflict.battleSizes := by decide
  obtain ⟨r, _, _, heq⟩ :=
    hall triangleConflict (fun _ ↦ prodFn2) (fun _ _ ↦ isContestProdFn_prodFn2)
      quadCost isEffortNeutral_triangleConflict_prodFn2.1 hcard 2 hk2
  exact not_exists_unit_tullock_prodFn2 ⟨r, heq⟩

end ErrataCounterexamples

end Papers.arxiv_2302_09861
