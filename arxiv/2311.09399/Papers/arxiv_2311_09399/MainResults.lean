module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import Papers.arxiv_2311_09399.Preliminary
public import Papers.arxiv_2311_09399.FreimanReduction
public import Papers.arxiv_2311_09399.IndependentReduction
public import Papers.arxiv_2311_09399.DependentReduction
public import Papers.arxiv_2311_09399.UpperBound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for `arXiv:2311.09399v1`

Assembly of the main results of Krachun and Petrov (*"Tight lower bound on $|A+\lambda A|$ for
algebraic integer $\lambda$"*, `arXiv:2311.09399v1`), proving Theorem 1 (`thm:main-operator`) and
Theorem 2 (`thm:main-number`) unconditionally under standard Lean axioms, together with concrete
non-vacuity instantiations for $\lambda = i$, $\lambda = \sqrt{2}$, and the $90^\circ$ lattice
rotation on $\mathbb{R}^2$.

## Main declarations

* `theorem_main_operator_lower_bound_int`: Asymptotic lower bound over $\mathbb{Z}^d$ by strong
  induction on the dimension $d \ge 1$, combining the singular/$-1$-eigenvalue boundary cases,
  Lemma 3.5 (`lemma_shift_in_centered_GAP`), Case 1 (`case1_dependent_krylov_lower_bound`), and
  Case 2 (`case2_independent_krylov_lower_bound`).
* `theorem_main_operator_lower_bound_eps`, `theorem_main_operator_lower_bound`: Lower bound
  $H^\circ(\mathcal{T}) \le \liminf_{|A|\to\infty} |A + \mathcal{T} A| / |A|$ over $\mathbb{R}^d$
  via Lemma 3.4 (`real_to_int_sumDilate_reduction`).
* `theorem_main_operator_of_extends`, `theorem_main_operator`,
  `theorem_main_operator_conjecture`: Theorem 1 (`thm:main-operator`), proving
  $\liminf_{|A|\to\infty,\, A\subset\mathbb{R}^d} |A + \mathcal{T} A| / |A| = H^\circ(\mathcal{T})$
  for every $\mathcal{T} \in \mathrm{End}(\mathbb{R}^d)$ with
  $\mathcal{T}(\mathbb{Z}^d) \subset \mathbb{Z}^d$ ($d \ge 1$).
* `theorem_main_number`: Theorem 2 (`thm:main-number`), proving
  $\liminf_{|A|\to\infty,\, A\subset\mathbb{C}} |A + \lambda A| / |A| = H(f) = \prod (1 +
  |\lambda_i|)$ for every algebraic integer $\lambda \in \mathbb{C}$ with minimal polynomial $f \in
  \mathbb{Z}[x]$.
* `theorem_main_number_I`, `theorem_main_number_sqrt_two`, `theorem_main_operator_rot90`:
  Concrete non-vacuity witnesses on $\lambda = i$, $\lambda = \sqrt{2}$, and the $2\times 2$
  quarter-turn lattice endomorphism.

## Source correspondence

`arXiv:2311.09399v1`: Section 1, Theorem 1 (`thm:main-operator`, ll. 158–163), Theorem 2
(`thm:main-number`, ll. 165–173); Section 2, proof of Theorem 2 given Theorem 1 (ll. 232–242) and
proof of the upper bound in Theorem 1 (ll. 250–260); Section 3.2, proof of Theorem 1 given Lemma 3.1
(ll. 576–686).

## Formalization Notes

None in the statements of Theorems 1 and 2 themselves; the upstream Case-1 errata in Lemmas 3.2
and 3.5 are disproved and repaired in `Papers.arxiv_2311_09399.FreimanReduction` and documented
in `Papers/arxiv_2311_09399/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2311_09399

open AddCommGroup Finset
open scoped Pointwise Polynomial

/-! ### 1. Lower Bound Assembly for Theorem 1 (`thm:main-operator`) -/

section MainOperatorLowerBound

private lemma injective_int_of_det_real_ne_zero {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal T_ℤ) ≠ 0) :
    Function.Injective T_ℤ := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (intEndToReal T_ℤ)).mpr (Ne.isUnit hdet)
  have hreal_inj : Function.Injective (intEndToReal T_ℤ) := fun a b hab ↦ by
    have h1 := congrArg (↑u⁻¹ : Module.End ℝ (Fin d → ℝ)) hab
    have hinv : (↑u⁻¹ : Module.End ℝ (Fin d → ℝ)) * intEndToReal T_ℤ = 1 := by
      rw [← hu]; exact Units.inv_mul u
    have hmul : ∀ z : Fin d → ℝ,
        (↑u⁻¹ : Module.End ℝ (Fin d → ℝ)) (intEndToReal T_ℤ z) = z := fun z ↦ by
      change ((↑u⁻¹ : Module.End ℝ (Fin d → ℝ)) * intEndToReal T_ℤ) z = z
      rw [hinv]; rfl
    rwa [hmul, hmul] at h1
  intro x y hxy
  funext i
  have hreal : intEndToReal T_ℤ (fun j ↦ (x j : ℝ)) = intEndToReal T_ℤ (fun j ↦ (y j : ℝ)) := by
    rw [intEndToReal_apply_int, intEndToReal_apply_int, hxy]
  exact Int.cast_injective (congrFun (hreal_inj hreal) i)

private lemma card_vadd_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : G) (A : Finset G) : (v +ᵥ A).card = A.card := by
  rw [Finset.vadd_finset_def]
  exact Finset.card_image_of_injective A (add_right_injective v)

private lemma card_le_pow_max_length {G : Type*} [AddCommGroup G]
    (P : CenteredProgression G) (j₀ : Fin P.dim)
    (hmax : ∀ s : Fin P.dim, P.length s ≤ P.length j₀) :
    P.toFinset.card ≤ (2 * P.length j₀ + 1) ^ P.dim := by
  calc
    P.toFinset.card ≤ P.volume := P.card_toFinset_le_volume
    _ = ∏ s : Fin P.dim, (2 * P.length s + 1) := P.volume_def
    _ ≤ ∏ _s : Fin P.dim, (2 * P.length j₀ + 1) :=
        Finset.prod_le_prod fun s _ ↦ by have := hmax s; omega
    _ = (2 * P.length j₀ + 1) ^ P.dim := by simp

/-- **Asymptotic lower bound over `ℤ^d` (Section 3.2)**: for every `d ≥ 1`, integer lattice
endomorphism `T_ℤ : End ℤ (Fin d → ℤ)` with `H^\circ(T_ℤ) = h_circ`, and `η > 0`, every
sufficiently large finite set `A ⊆ ℤ^d` satisfies `(h_circ - η) |A| ≤ |A + T_ℤ A|`. -/
theorem theorem_main_operator_lower_bound_int :
    ∀ {d : ℕ}, 1 ≤ d →
      ∀ (T_ℤ : Module.End ℤ (Fin d → ℤ)) {h_circ : ℝ},
        (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion →
        ∀ η > 0, ∃ M₀ : ℕ, ∀ A : Finset (Fin d → ℤ), M₀ ≤ A.card →
          (h_circ - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd T_ℤ h_circ hh η hη
    by_cases hdet : LinearMap.det (intEndToReal T_ℤ) = 0
    · refine ⟨1, fun A hA ↦ ?_⟩
      have hh1 : h_circ = 1 := WithTop.coe_injective <| by
        rw [hh, circDilateExpansion_eq_one_of_det_eq_zero T_ℤ hdet]; rfl
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hle : (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_sumDilate T_ℤ hAne
      rw [hh1]
      nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) from Nat.cast_nonneg _]
    · by_cases hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) = 0
      · exact lower_bound_of_det_one_add_eq_zero T_ℤ hdet hdet1 hh η hη
      · classical
        have hT_inj : Function.Injective T_ℤ := injective_int_of_det_real_ne_zero T_ℤ hdet
        have hh_ge1 : 1 ≤ h_circ := WithTop.coe_le_coe.mp <| by
          rw [hh]; exact LinearMap.one_le_circDilateExpansion (intEndToReal T_ℤ)
        let γ : ℕ → ℕ → ℕ :=
          fun r n ↦ step3KOf T_ℤ (step1Lambda d (r + 1) n) (step1K d (r + 1) n) n
        obtain ⟨n₀, hgap_all⟩ := lemma_shift_in_centered_GAP T_ℤ hT_inj h_circ
        obtain ⟨F, hF, hgap⟩ := hgap_all γ
        have ih' : ∀ {r : ℕ}, 1 ≤ r → r < d → ∀ (S_ℤ : Module.End ℤ (Fin r → ℤ)) {hS : ℝ},
            (hS : WithTop ℝ) = (intEndToReal S_ℤ).circDilateExpansion →
            ∀ η' > 0, ∃ M₀ : ℕ, ∀ B : Finset (Fin r → ℤ), M₀ ≤ B.card →
              (hS - η') * (B.card : ℝ) ≤ ((Finset.sumDilate S_ℤ B).card : ℝ) :=
          fun {r} hr hlt S_ℤ {hS} hhS η' hη' ↦ ih r hlt hr S_ℤ hhS η' hη'
        obtain ⟨L₁, _hL₁_pos, hcase1⟩ :=
          case1_dependent_krylov_lower_bound T_ℤ hdet1 hh ih' F hη
        obtain ⟨L₂, _hL₂_pos, hcase2⟩ :=
          case2_independent_krylov_lower_bound hd T_ℤ hdet1 hh n₀ hF hη
        let L_req : ℕ := max L₁ L₂
        let M₀ : ℕ := max 2 ((2 * L_req + 1) ^ n₀ + 1)
        refine ⟨M₀, fun A hA ↦ ?_⟩
        by_cases hbig : h_circ * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℤ A).card : ℝ)
        · nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) from Nat.cast_nonneg _]
        · have hsmall : ((Finset.sumDilate T_ℤ A).card : ℝ) ≤ h_circ * (A.card : ℝ) :=
            le_of_not_ge hbig
          have hA_ge2 : 2 ≤ A.card := le_trans (le_max_left _ _) hA
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, P, _hxA, hPdim_le, hPprop, hA'sub, hTA'sub, hPcard, hPkprop⟩ :=
            hgap A hAne hsmall
          set A' : Finset (Fin d → ℤ) := (-x) +ᵥ A
          have hA'_card : A'.card = A.card := card_vadd_eq (-x) A
          have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
          have hA'_sum : (Finset.sumDilate T_ℤ A').card = (Finset.sumDilate T_ℤ A).card :=
            card_sumDilate_vadd (fun u v ↦ T_ℤ.map_add u v) (-x) A
          have hPcard' : (P.toFinset.card : ℝ) ≤ F * (A'.card : ℝ) := by
            rwa [hA'_card]
          have hPdim1 : 1 ≤ P.dim := by
            by_contra h0
            have hdim0 : P.dim = 0 := by omega
            have hvol1 : P.volume = 1 := by
              rw [P.volume_def]
              exact Finset.prod_eq_one fun i _ ↦ absurd i.isLt (by omega)
            have hle1 : A'.card ≤ 1 :=
              (Finset.card_le_card hA'sub).trans (P.card_toFinset_le_volume.trans_eq hvol1)
            omega
          have hFin_ne : (Finset.univ : Finset (Fin P.dim)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ P.length hFin_ne
          have hmax : ∀ s : Fin P.dim, P.length s ≤ P.length j₀ :=
            fun s ↦ hj₀_max s (Finset.mem_univ s)
          have hL_req_le : L_req ≤ P.length j₀ := by
            by_contra hlt
            have hle_base : 2 * P.length j₀ + 1 ≤ 2 * L_req + 1 := by omega
            have hcard_le : A'.card ≤ (2 * L_req + 1) ^ n₀ := by
              calc
                A'.card ≤ P.toFinset.card := Finset.card_le_card hA'sub
                _ ≤ (2 * P.length j₀ + 1) ^ P.dim := card_le_pow_max_length P j₀ hmax
                _ ≤ (2 * L_req + 1) ^ P.dim := Nat.pow_le_pow_left hle_base P.dim
                _ ≤ (2 * L_req + 1) ^ n₀ := Nat.pow_le_pow_right (by omega) hPdim_le
            have hA_gt : (2 * L_req + 1) ^ n₀ + 1 ≤ A'.card := by
              rw [hA'_card]; exact le_trans (le_max_right _ _) hA
            omega
          have hL₁_le : L₁ ≤ P.length j₀ := le_trans (le_max_left _ _) hL_req_le
          have hL₂_le : L₂ ≤ P.length j₀ := le_trans (le_max_right _ _) hL_req_le
          rw [← hA'_card, ← hA'_sum]
          by_cases hIndep : LinearIndependent ℚ
              (fun j : Fin d ↦ fun i : Fin d ↦
                (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ))
          · have hPkprop' : P.IsKProper
                (step3KOf T_ℤ (step1Lambda d (#P.toFinset / #A' + 1) P.dim)
                  (step1K d (#P.toFinset / #A' + 1) P.dim) P.dim) := by
              rw [hA'_card]
              exact hPkprop
            exact hcase2 P hPprop hPdim1 hPdim_le A' hA'_ne hA'sub hTA'sub hPcard'
              j₀ hmax hL₂_le hPkprop' hIndep
          · exact hcase1 P hPprop A' hA'_ne hA'sub hPcard' j₀ hL₁_le hIndep

/-- Explicit `(η, M₀)` form of the lower bound in Theorem 1 over `ℝ^d`: lifting
`theorem_main_operator_lower_bound_int` from `ℤ^d` to `ℝ^d` via Lemma 3.4
(`real_to_int_sumDilate_reduction`). -/
theorem theorem_main_operator_lower_bound_eps {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ))
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = T_ℝ.circDilateExpansion) :
    ∀ η > 0, ∃ M₀ : ℕ, ∀ A : Finset (Fin d → ℝ), M₀ ≤ A.card →
      (h_circ - η) * (A.card : ℝ) ≤ ((Finset.sumDilate T_ℝ A).card : ℝ) := by
  intro η hη
  have hh' : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion :=
    hh.trans (circDilateExpansion_eq_intEndToReal T_ℤ T_ℝ hℝ)
  obtain ⟨M₀, hM₀⟩ := theorem_main_operator_lower_bound_int hd T_ℤ hh' η hη
  refine ⟨M₀, fun A hA ↦ ?_⟩
  obtain ⟨B, hB_card, hB_le⟩ := real_to_int_sumDilate_reduction T_ℤ T_ℝ hℝ A
  have hbound := hM₀ B (by omega)
  rw [hB_card] at hbound
  exact hbound.trans (by exact_mod_cast hB_le)

/-- Lower bound for the asymptotic dilation ratio of a lattice endomorphism: for `1 ≤ d` and any
real linear extension `T_ℝ` of an integer endomorphism `T_ℤ` on `ℤ^d`,
`H^\circ(T_ℝ) ≤ liminf_{|A| → ∞} |A + T_ℝ A| / |A|`. -/
theorem theorem_main_operator_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion.toEReal ≤ LinearMap.asympDilateRatio T_ℝ := by
  have hne : T_ℝ.circDilateExpansion ≠ ⊤ :=
    LinearMap.circDilateExpansion_ne_top_of_extends hd T_ℤ T_ℝ hℝ
  obtain ⟨h_circ, hh⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hh, WithTop.toEReal_coe, LinearMap.coe_le_asympDilateRatio_iff]
  exact theorem_main_operator_lower_bound_eps hd T_ℤ T_ℝ hℝ hh

end MainOperatorLowerBound

/-! ### 2. Main Theorems: Theorem 1 (`thm:main-operator`) and Theorem 2 (`thm:main-number`) -/

section MainTheorems

/-- **Theorem 1 (`thm:main-operator`) for an explicit integer lattice endomorphism**:
for `1 ≤ d` and any real linear extension `T_ℝ` of `T_ℤ : End ℤ (Fin d → ℤ)`,
`LinearMap.SumDilateOperatorConjecture T_ℝ` holds, i.e.,
`liminf_{|A| → ∞} |A + T_ℝ A| / |A| = H^\circ(T_ℝ)`. -/
theorem theorem_main_operator_of_extends {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    LinearMap.SumDilateOperatorConjecture T_ℝ := by
  rw [LinearMap.sumDilateOperatorConjecture_def]
  intro hd
  exact le_antisymm
    (theorem_main_operator_upper_bound hd T_ℤ T_ℝ hℝ)
    (theorem_main_operator_lower_bound hd T_ℤ T_ℝ hℝ)

private noncomputable def latticeRestriction {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ v : Fin d → ℤ, ∃ w : Fin d → ℤ,
      T (fun i ↦ (v i : ℝ)) = fun i ↦ (w i : ℝ)) :
    Module.End ℤ (Fin d → ℤ) where
  toFun v := Classical.choose (hT v)
  map_add' v w := funext fun i ↦ by
    have hv := Classical.choose_spec (hT v)
    have hw := Classical.choose_spec (hT w)
    have hvw := Classical.choose_spec (hT (v + w))
    have hadd : (fun j : Fin d ↦ (((v + w) j : ℤ) : ℝ)) =
        (fun j ↦ (v j : ℝ)) + (fun j ↦ (w j : ℝ)) := by ext j; simp
    have heq := hvw.symm.trans (by rw [hadd, map_add, hv, hw])
    exact Int.cast_injective (by simpa using congrFun heq i)
  map_smul' c v := funext fun i ↦ by
    have hv := Classical.choose_spec (hT v)
    have hcv := Classical.choose_spec (hT (c • v))
    have hsmul : (fun j : Fin d ↦ (((c • v) j : ℤ) : ℝ)) =
        (c : ℝ) • (fun j ↦ (v j : ℝ)) := by ext j; simp
    have heq := hcv.symm.trans (by rw [hsmul, map_smul, hv])
    have hi : (((Classical.choose (hT (c • v)) i : ℤ) : ℝ)) =
        (c : ℝ) * (((Classical.choose (hT v) i : ℤ) : ℝ)) := congrFun heq i
    have hi' : (((Classical.choose (hT (c • v)) i : ℤ) : ℝ)) =
        (((c * Classical.choose (hT v) i : ℤ) : ℝ)) := by
      push_cast; exact hi
    exact Int.cast_injective hi'

private lemma latticeRestriction_extends {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ v : Fin d → ℤ, ∃ w : Fin d → ℤ,
      T (fun i ↦ (v i : ℝ)) = fun i ↦ (w i : ℝ)) (v : Fin d → ℤ) :
    T (fun i ↦ (v i : ℝ)) = fun i ↦ (latticeRestriction T hT v i : ℝ) :=
  Classical.choose_spec (hT v)

/-- **Theorem 1 (`thm:main-operator`, `main.tex:158-163`)**: let `T : End ℝ (ℝ^d)` (`1 ≤ d`) be
a linear operator preserving the integer lattice `ℤ^d` (i.e. `T(ℤ^d) ⊆ ℤ^d`). Then
`liminf_{|A| → ∞, A ⊂ ℝ^d} |A + T A| / |A| = H^\circ(T)`. -/
theorem theorem_main_operator {d : ℕ} (hd : 1 ≤ d)
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ v : Fin d → ℤ, ∃ w : Fin d → ℤ,
      T (fun i ↦ (v i : ℝ)) = fun i ↦ (w i : ℝ)) :
    LinearMap.asympDilateRatio T = T.circDilateExpansion.toEReal :=
  (LinearMap.sumDilateOperatorConjecture_iff hd T).mp <|
    theorem_main_operator_of_extends (latticeRestriction T hT) T
      (latticeRestriction_extends T hT)

/-- **Theorem 1 (`thm:main-operator`)** packaged as `LinearMap.SumDilateOperatorConjecture`. -/
theorem theorem_main_operator_conjecture {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ v : Fin d → ℤ, ∃ w : Fin d → ℤ,
      T (fun i ↦ (v i : ℝ)) = fun i ↦ (w i : ℝ)) :
    LinearMap.SumDilateOperatorConjecture T := by
  rw [LinearMap.sumDilateOperatorConjecture_def]
  exact fun hd ↦ theorem_main_operator hd T hT

/-- **Theorem 2 (`thm:main-number`, `main.tex:165-173`)**: let `μ : ℂ` be an algebraic integer.
Then `Complex.SumDilateAlgebraicConjecture μ` holds, and for every irreducible `f : ℤ[X]` with
`f(μ) = 0`, `liminf_{|A| → ∞, A ⊂ ℂ} |A + μ A| / |A| = H(f) = ∏ (1 + |z|)` where the product runs
over all algebraic conjugates `z` of `μ`. -/
theorem theorem_main_number {μ : ℂ} (hμ : IsIntegral ℤ μ) :
    Complex.SumDilateAlgebraicConjecture μ ∧
      ∀ {f : ℤ[X]}, Irreducible f → Polynomial.aeval μ f = 0 →
        LinearMap.asympDilateRatio (fun x : ℂ ↦ μ * x) = (f.intDilateFactor : EReal) ∧
        f.intDilateFactor =
          ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ 1 + ‖z‖)).prod :=
  theorem_main_number_of_main_operator
    (fun _ T_ℤ ↦
      theorem_main_operator_of_extends T_ℤ (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ))
    hμ

end MainTheorems

/-! ### 3. Concrete Non-Vacuity Instantiations -/

section ConcreteWitnesses

private lemma irreducible_quadratic_of_no_root {p : ℚ[X]} (hp_deg : p.natDegree = 2)
    (hno : ∀ r : ℚ, p.eval r ≠ 0) : Irreducible p := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_deg
  have hnot_unit : ¬ IsUnit p := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ hp_ne (by rw [hab, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 ↦ hp_ne (by rw [hab, h0, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
  by_cases ha0 : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ ha_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero]))
  · by_cases hb0 : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ hb_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero]))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.coeff 1 ≠ 0 := by
        rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne
      let r : ℚ := -(a.coeff 0) / a.coeff 1
      have ha_eval : a.eval r = 0 := by
        rw [Polynomial.eval_eq_sum_range, ha1, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, r]
        field_simp [hlc]
        ring
      exact hno r (by rw [hab, Polynomial.eval_mul, ha_eval, zero_mul])

private lemma monic_X_sq_add_one_int : (Polynomial.X ^ 2 + 1 : ℤ[X]).Monic := by
  rw [show (1 : ℤ[X]) = Polynomial.C 1 from rfl]
  exact (Polynomial.monic_X_pow 2).add_of_left
    (lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; decide))

private lemma monic_X_sq_sub_two_int : (Polynomial.X ^ 2 - 2 : ℤ[X]).Monic := by
  rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl]
  exact (Polynomial.monic_X_pow 2).sub_of_left
    (lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; decide))

private lemma irreducible_X_sq_add_one_int : Irreducible (Polynomial.X ^ 2 + 1 : ℤ[X]) := by
  refine (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    monic_X_sq_add_one_int).mpr ?_
  have hmap : (Polynomial.X ^ 2 + 1 : ℤ[X]).map (algebraMap ℤ ℚ) = Polynomial.X ^ 2 + 1 := by
    simp
  rw [hmap]
  refine irreducible_quadratic_of_no_root ?_ fun r hr ↦ ?_
  · rw [show (1 : ℚ[X]) = Polynomial.C 1 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  · have hval : r ^ 2 + 1 = 0 := by simpa using hr
    nlinarith [sq_nonneg r]

private lemma irreducible_X_sq_sub_two_int : Irreducible (Polynomial.X ^ 2 - 2 : ℤ[X]) := by
  refine (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    monic_X_sq_sub_two_int).mpr ?_
  have hmap : (Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℚ) = Polynomial.X ^ 2 - 2 := by
    simp
  rw [hmap]
  refine irreducible_quadratic_of_no_root ?_ fun r hr ↦ ?_
  · rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  · have hval : r ^ 2 = 2 := by
      have h0 : r ^ 2 - 2 = 0 := by simpa using hr
      linarith
    have hnum : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
      have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den]
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have hq' : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hq
        linarith
      exact_mod_cast hq'
    have hdvd_num : (2 : ℤ) ∣ r.num :=
      (Int.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow ⟨(r.den : ℤ) ^ 2, hnum⟩
    rcases hdvd_num with ⟨k, hk⟩
    have hden2 : (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by rw [hk] at hnum; linarith
    have hdvd_den : (2 : ℤ) ∣ (r.den : ℤ) :=
      (Int.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow ⟨k ^ 2, hden2⟩
    have hg : 2 ∣ Nat.gcd r.num.natAbs r.den :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp ⟨k, hk⟩) (Int.ofNat_dvd.mp hdvd_den)
    rw [r.reduced] at hg
    omega

private lemma intDilateFactor_X_sq_add_one : (Polynomial.X ^ 2 + 1 : ℤ[X]).intDilateFactor = 4 := by
  have hsplit : (Polynomial.X ^ 2 + 1 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    ring_nf
    rw [show Polynomial.C Complex.I ^ 2 = Polynomial.C (Complex.I ^ 2) from
      (map_pow Polynomial.C Complex.I 2).symm, Complex.I_sq, map_neg, map_one]
    ring
  rw [Polynomial.intDilateFactor_eq_dilateFactor_map, hsplit, Polynomial.dilateFactor_mul,
    Polynomial.dilateFactor_X_sub_C, Polynomial.dilateFactor_X_add_C, Complex.norm_I]
  norm_num

/-- Concrete non-vacuity instantiation of Theorem 2 for the imaginary unit `μ = i`:
`liminf_{|A| → ∞} |A + i A| / |A| = (1 + |i|)(1 + |-i|) = 4`. -/
theorem theorem_main_number_I :
    LinearMap.asympDilateRatio (fun x : ℂ ↦ Complex.I * x) = (4 : EReal) := by
  have hroot : Polynomial.aeval Complex.I (Polynomial.X ^ 2 + 1 : ℤ[X]) = 0 := by simp
  have hμ : IsIntegral ℤ Complex.I := ⟨Polynomial.X ^ 2 + 1, monic_X_sq_add_one_int, hroot⟩
  have ⟨hratio, _⟩ := (theorem_main_number hμ).2 irreducible_X_sq_add_one_int hroot
  rw [hratio, intDilateFactor_X_sq_add_one]
  rfl

/-- Concrete non-vacuity instantiation of Theorem 2 for `μ = √2`:
`liminf_{|A| → ∞} |A + √2 A| / |A| = (1 + √2)^2`. -/
theorem theorem_main_number_sqrt_two :
    LinearMap.asympDilateRatio (fun x : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ) * x) =
      (((1 + Real.sqrt 2) ^ 2 : ℝ) : EReal) := by
  set μ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hμ_sq : μ ^ 2 = 2 := by
    rw [show μ ^ 2 = (((Real.sqrt 2) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hroot : Polynomial.aeval μ (Polynomial.X ^ 2 - 2 : ℤ[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, hμ_sq, sub_self]
  have hμ : IsIntegral ℤ μ := ⟨Polynomial.X ^ 2 - 2, monic_X_sq_sub_two_int, hroot⟩
  have ⟨hratio, _⟩ := (theorem_main_number hμ).2 irreducible_X_sq_sub_two_int hroot
  have hfac : (Polynomial.X ^ 2 - 2 : ℤ[X]).intDilateFactor = (1 + Real.sqrt 2) ^ 2 := by
    have hsplit : (Polynomial.X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ) =
        (Polynomial.X - Polynomial.C μ) * (Polynomial.X + Polynomial.C μ) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      ring_nf
      rw [show Polynomial.C μ ^ 2 = Polynomial.C (μ ^ 2) from
        (map_pow Polynomial.C μ 2).symm, hμ_sq, map_ofNat]
      ring
    have hnorm : ‖μ‖ = Real.sqrt 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [Polynomial.intDilateFactor_eq_dilateFactor_map, hsplit, Polynomial.dilateFactor_mul,
      Polynomial.dilateFactor_X_sub_C, Polynomial.dilateFactor_X_add_C, hnorm]
    ring
  rw [hratio, hfac]

/-- Concrete non-vacuity instantiation of Theorem 1 on `ℝ^2` for the $90^\circ$ rotation
endomorphism `T(x₀, x₁) = (-x₁, x₀)`: `liminf_{|A| → ∞} |A + T A| / |A| = 4`. -/
theorem theorem_main_operator_rot90 :
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      Matrix.toLin' ![![(0 : ℝ), -1], ![1, 0]]
    LinearMap.asympDilateRatio T = (4 : EReal) := by
  intro T
  let M_ℤ : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]
  let T_ℤ : Module.End ℤ (Fin 2 → ℤ) := Matrix.toLin' M_ℤ
  have hℝ : ∀ v : Fin 2 → ℤ, T (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ) := fun v ↦ by
    ext i
    change (Matrix.mulVec ![![(0 : ℝ), -1], ![1, 0]] (fun j ↦ (v j : ℝ))) i =
      ((Matrix.mulVec M_ℤ v i : ℤ) : ℝ)
    fin_cases i
    · simp [M_ℤ, Matrix.mulVec, dotProduct]
    · simp [M_ℤ, Matrix.mulVec, dotProduct]
  have hchar_Z : T_ℤ.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly_toLin' M_ℤ, Matrix.charpoly_fin_two]
    have htr : M_ℤ.trace = 0 := by decide
    have hdet : M_ℤ.det = 1 := by decide
    rw [htr, hdet]
    simp
  have hconj := theorem_main_operator_of_extends T_ℤ T hℝ
  have hratio := (LinearMap.sumDilateOperatorConjecture_iff_of_extends_irreducible
    (by omega : 1 ≤ 2) T_ℤ T hℝ (hchar_Z ▸ irreducible_X_sq_add_one_int)).mp hconj
  rw [hchar_Z, intDilateFactor_X_sq_add_one] at hratio
  exact hratio

end ConcreteWitnesses

end Papers.arxiv_2311_09399
