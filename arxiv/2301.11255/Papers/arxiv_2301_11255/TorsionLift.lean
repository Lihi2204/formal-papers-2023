module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.PolynomialWeyl
public import Papers.arxiv_2301_11255.TorsionLiftAvg
public import Papers.arxiv_2301_11255.WeylAction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Papers.arxiv_2301_11255.CountableAbelian
import Papers.arxiv_2301_11255.TorsionLiftCore

/-!
# Prime-Torsion Lifting in $\mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$

Formalizes the prime-torsion lifting step used in Theorem 8.3 of Tom Meyerovitch, Shrey Sanadhya,
and Yaar Solomon,
*Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis
2024:13): if a subset $A \subseteq \mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$ ($p$ prime)
and a nonempty proper subset $F_0 \subset \mathbb{Z}/p\mathbb{Z}$ have $\{0, 1\}$-valued
fiberwise convolution $h(x, t) = \sum_{f \in F_0} 1_A(x, t - f)$ that is $1$-periodic on
every coset of a finite-index subgroup $\Lambda \le \mathbb{Z}^2$ for each
$t \in \mathbb{Z}/p\mathbb{Z}$, then $1_A(\cdot, s)$ is $1$-periodic on every coset of a
finite-index subgroup $\Gamma \le \mathbb{Z}^2$, and hence $A$ is piecewise $1$-periodic in
$\mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$.

## Main declarations

- `exists_finiteIndex_isKPeriodicOnCoset_of_conv_zmod_prime`: coset-level prime-torsion lifting
  from fiberwise `1`-periodicity of `1_{F₀} * 1_A` to fiberwise `1`-periodicity of `1_A`.
- `piecewise_periodic_of_conv_zmod_prime`: piecewise `1`-periodicity of
  `A ⊆ (Fin 2 → ℤ) × ZMod p` under the same hypotheses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`):
- **Section 8.4** (lines 1397–1411): prime-torsion lifting deduction for
  `\label{thm:tiling_Z2_times_prime}` combining `\label{lem:Z_mod_p_invertible}`, and
  `\label{thm:weyl_equidist_zd}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

section MainLifting

/-- **Coset-level Prime-Torsion Lifting Theorem**:
for a prime `p`, nonempty proper `F₀ ⊂ ZMod p`, and `A ⊆ (Fin 2 → ℤ) × ZMod p`, if the fiberwise
convolution `h x t = ∑ f ∈ F₀, 1_A (x, t - f)` takes values in `{0, 1}` and is `1`-periodic on
every coset of a finite-index subgroup `Λ ≤ ℤ²` for each `t : ZMod p`, then there exists a
finite-index subgroup `Γ ≤ ℤ²` such that `1_A (·, s)` is `1`-periodic on every coset of `Γ` for
each `s : ZMod p`. -/
theorem exists_finiteIndex_isKPeriodicOnCoset_of_conv_zmod_prime {p : ℕ} [Fact p.Prime]
    {F₀ : Finset (ZMod p)} (hF₀_ne : F₀.Nonempty) (hF₀_proper : F₀ ≠ Finset.univ)
    {A : Set ((Fin 2 → ℤ) × ZMod p)}
    (hh01 : ∀ (x : Fin 2 → ℤ) (t : ZMod p),
      (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 0 ∨
      (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 1)
    (hΛ : ∃ Λ : AddSubgroup (Fin 2 → ℤ), Λ.FiniteIndex ∧
      ∀ (t : ZMod p) (u : Fin 2 → ℤ), IsKPeriodicOnCoset 1 Λ u
        (fun x ↦ ∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f))) :
    ∃ Γ : AddSubgroup (Fin 2 → ℤ), Γ.FiniteIndex ∧
      ∀ (s : ZMod p) (u : Fin 2 → ℤ), IsKPeriodicOnCoset 1 Γ u
        (fun x ↦ Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, s)) := by
  classical
  let a : (Fin 2 → ℤ) → ZMod p → ℤ := fun x s ↦
    Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, s)
  let h : (Fin 2 → ℤ) → ZMod p → ℤ := fun x t ↦ ∑ f ∈ F₀, a x (t - f)
  obtain ⟨Λ, hΛ_fin, hΛ_per⟩ := hΛ
  obtain ⟨g_inv, hg_inv, _⟩ := exists_conv_inv_zmod_prime hF₀_ne hF₀_proper
  have ha_rec : ∀ (x : Fin 2 → ℤ) (s : ZMod p),
      (a x s : ℚ) = ∑ t : ZMod p, g_inv (s - t) * (h x t : ℚ) := fun x s ↦ by
    simpa using deconv_zmod_prime (R := ℚ) hg_inv (φ := fun t ↦ (a x t : ℚ))
      (ψ := fun t ↦ (h x t : ℚ)) (fun t ↦ by dsimp only [h]; push_cast; rfl) s
  suffices hstep_u : ∀ u : Fin 2 → ℤ, u - 0 ∈ (⊤ : AddSubgroup (Fin 2 → ℤ)) →
      ∃ Γu : AddSubgroup (Fin 2 → ℤ), Γu ≤ Λ ∧ Γu.FiniteIndex ∧
        ∀ (s : ZMod p) (w : Fin 2 → ℤ), w - u ∈ Λ → IsKPeriodicOnCoset 1 Γu w (fun x ↦ a x s) by
    obtain ⟨Γ, _, hΓ_fin, hΓ_per⟩ :=
      exists_finiteIndex_of_per_subcoset (Λ₁ := Λ) (Λ₂ := ⊤) hΛ_fin 0 hstep_u
    exact ⟨Γ, hΓ_fin, fun s u ↦ hΓ_per s u trivial⟩
  intro u _
  choose L_t _ hLt_rank hLt_per using fun t : ZMod p ↦ isKPeriodicOnCoset_iff.mp (hΛ_per t u)
  let Λ' : AddSubgroup (Fin 2 → ℤ) := Λ ⊓ ⨅ (t : ZMod p) (_ : (L_t t).FiniteIndex), L_t t
  have hΛ'_fin : Λ'.FiniteIndex := by
    have _ : Λ.FiniteIndex := hΛ_fin
    have _ : (⨅ (t : ZMod p) (_ : (L_t t).FiniteIndex), L_t t).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf fun t ↦ finiteIndex_iInf_prop fun hf ↦ hf
    exact inferInstance
  suffices hsub_w : ∀ w : Fin 2 → ℤ, w - u ∈ Λ →
      ∃ Γw : AddSubgroup (Fin 2 → ℤ), Γw ≤ Λ' ∧ Γw.FiniteIndex ∧
        ∀ (s : ZMod p) (z' : Fin 2 → ℤ), z' - w ∈ Λ' →
          IsKPeriodicOnCoset 1 Γw z' (fun x ↦ a x s) by
    obtain ⟨Γu, hΓu_le, hΓu_fin, hΓu_per⟩ :=
      exists_finiteIndex_of_per_subcoset (Λ₁ := Λ') (Λ₂ := Λ) hΛ'_fin u hsub_w
    exact ⟨Γu, hΓu_le.trans inf_le_left, hΓu_fin, hΓu_per⟩
  -- Step 1 on a fixed coset `w + Λ' ⊆ u + Λ`
  intro w hwu
  let T₀ : Finset (ZMod p) := Finset.univ.filter fun t ↦ ∀ x, x - w ∈ Λ' → h x t = h w t
  let T_act : Finset (ZMod p) := Finset.univ \ T₀
  have hact_rank : ∀ t ∈ T_act, Module.rank ℤ (L_t t) = (1 : Cardinal) := fun t ht ↦ by
    have hnot : ¬ (L_t t).FiniteIndex := fun hfin ↦ (Finset.mem_sdiff.mp ht).2 <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun x hxw ↦ by
        have hstep := hLt_per t w hwu (x - w)
          ((AddSubgroup.mem_iInf.mp ((AddSubgroup.mem_iInf.mp hxw.2) t)) hfin)
        simpa [add_sub_cancel] using hstep⟩
    have hge : (1 : Cardinal) ≤ Module.rank ℤ (L_t t) := by simpa using hLt_rank t
    have hle : Module.rank ℤ (L_t t) ≤ (2 : Cardinal) :=
      rank_addSubgroup_le (rank_int_pi_fin 2) (L_t t)
    have hne2 : Module.rank ℤ (L_t t) ≠ (2 : Cardinal) := mt (finiteIndex_iff_rank_eq _).mpr hnot
    obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt Cardinal.natCast_lt_aleph0)
    rw [hr] at hge hle hne2 ⊢; norm_cast at hge hle hne2 ⊢; omega
  let spans : Finset (Submodule ℝ (Fin 2 → ℝ)) := T_act.image fun t ↦ realSpan (L_t t)
  let m : ℕ := spans.card
  let eSp : Fin m ≃ {V // V ∈ spans} := (Fintype.equivFinOfCardEq (Fintype.card_coe spans)).symm
  let V : Fin m → Submodule ℝ (Fin 2 → ℝ) := fun j ↦ (eSp j).1
  have hV_inj : Function.Injective V := fun _ _ h ↦ eSp.injective (Subtype.ext h)
  let T : Fin m → Finset (ZMod p) := fun j ↦ T_act.filter fun t ↦ realSpan (L_t t) = V j
  have hT_ne : ∀ j : Fin m, (T j).Nonempty := fun j ↦ by
    obtain ⟨t, ht, hVt⟩ := Finset.mem_image.mp (eSp j).2; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hVt⟩⟩
  have hT_disj : Pairwise fun i j : Fin m ↦ Disjoint (T i) (T j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun t hti htj ↦
      hij (hV_inj ((Finset.mem_filter.mp hti).2.symm.trans (Finset.mem_filter.mp htj).2))
  have hT_part : ∀ t : ZMod p, t ∈ T₀ ∨ ∃ j : Fin m, t ∈ T j := fun t ↦ by
    by_cases ht0 : t ∈ T₀
    · exact Or.inl ht0
    · right
      have htA : t ∈ T_act := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht0⟩
      refine ⟨eSp.symm ⟨realSpan (L_t t), Finset.mem_image.mpr ⟨t, htA, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨htA, by simp [V]⟩⟩
  have hT_disj_T0 : ∀ j : Fin m, Disjoint (T j) T₀ := fun j ↦
    Finset.disjoint_left.mpr fun t htj ht0 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp htj).1).2 ht0
  let L : Fin m → AddSubgroup (Fin 2 → ℤ) := fun j ↦ (⨅ t ∈ T j, L_t t) ⊓ Λ'
  have hL_le : ∀ j : Fin m, L j ≤ Λ' := fun _ ↦ inf_le_right
  have hL_rank_span : ∀ j : Fin m, Module.rank ℤ (L j) = (1 : Cardinal) ∧ realSpan (L j) = V j :=
    fun j ↦ by
      have ⟨hr, hsp⟩ := rank_biInf_eq_one (hT_ne j)
        (fun t ht ↦ hact_rank t (Finset.mem_filter.mp ht).1)
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      have hr' : Module.rank ℤ (L j) = (1 : Cardinal) := by
        dsimp only [L]; rw [rank_inf_finiteIndex _ hΛ'_fin, hr]
      exact ⟨hr', (realSpan_eq_of_le_of_rank_one inf_le_left hr' hr).trans hsp⟩
  have hh_per_L : ∀ (j : Fin m) (t : ZMod p), t ∈ T j →
      ∀ x, x - w ∈ Λ' → ∀ l ∈ L j, h (x + l) t = h x t := fun j t ht x hxw l hl ↦
    hLt_per t x (by rw [show x - u = (x - w) + (w - u) by abel]; exact Λ.add_mem hxw.1 hwu)
      l ((AddSubgroup.mem_iInf.mp ((AddSubgroup.mem_iInf.mp hl.1) t)) ht)
  -- Direct cases `m = 0` and `m = 1`
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · refine ⟨Λ', le_rfl, hΛ'_fin, fun s z' hz' ↦ isKPeriodicOnCoset_iff.mpr
        ⟨Λ', le_rfl, (show ((1 : ℕ) : Cardinal) ≤ (2 : Cardinal) by norm_cast).trans
          ((finiteIndex_iff_le_rank Λ').mp hΛ'_fin), fun x hx l hl ↦ ?_⟩⟩
      have hxw : x - w ∈ Λ' := by
        rw [show x - w = (x - z') + (z' - w) by abel]; exact Λ'.add_mem hx hz'
      have hxlw : x + l - w ∈ Λ' := by
        rw [show x + l - w = (x - w) + l by abel]; exact Λ'.add_mem hxw hl
      refine Int.cast_injective (α := ℚ) ?_; rw [ha_rec (x + l) s, ha_rec x s]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (g_inv (s - t) * ·) ?_
      have ht0 : t ∈ T₀ := (hT_part t).resolve_right fun ⟨j, _⟩ ↦ by have := j.2; omega
      rw [(Finset.mem_filter.mp ht0).2 (x + l) hxlw, (Finset.mem_filter.mp ht0).2 x hxw]
    · let j₀ : Fin m := ⟨0, by omega⟩
      refine ⟨Λ', le_rfl, hΛ'_fin, fun s z' hz' ↦ isKPeriodicOnCoset_iff.mpr
        ⟨L j₀, hL_le j₀, by rw [(hL_rank_span j₀).1]; norm_cast, fun x hx l hl ↦ ?_⟩⟩
      have hxw : x - w ∈ Λ' := by
        rw [show x - w = (x - z') + (z' - w) by abel]; exact Λ'.add_mem hx hz'
      have hxlw : x + l - w ∈ Λ' := by
        rw [show x + l - w = (x - w) + l by abel]; exact Λ'.add_mem hxw (hL_le j₀ hl)
      refine Int.cast_injective (α := ℚ) ?_; rw [ha_rec (x + l) s, ha_rec x s]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (g_inv (s - t) * ·) ?_
      rcases hT_part t with ht0 | ⟨j, htj⟩
      · rw [(Finset.mem_filter.mp ht0).2 (x + l) hxlw, (Finset.mem_filter.mp ht0).2 x hxw]
      · have hj_eq : j = j₀ := Fin.ext (by have := j.2; dsimp only [j₀]; omega)
        subst hj_eq; rw [hh_per_L j₀ t htj x hxw l hl]
  -- Case `2 ≤ m`: apply `stabilizers_polynomials_finiteIndex` + `weyl_equidistribution_zd`
  let tilde_a : Fin m → ZMod p → (Fin 2 → ℤ) → ℝ := fun j s x ↦
    if x - w ∈ Λ' then ((∑ t ∈ T j, g_inv (s - t) * (h x t : ℚ) : ℚ) : ℝ) else 0
  let a0 : ZMod p → ℝ := fun s ↦ ((∑ t ∈ T₀, g_inv (s - t) * (h w t : ℚ) : ℚ) : ℝ)
  have hpart_sum : ∀ y, y - w ∈ Λ' → ∀ s : ZMod p,
      (∑ j : Fin m, tilde_a j s y) = (a y s : ℝ) - a0 s := fun y hy s ↦ by
    simp only [tilde_a, hy, ↓reduceIte]
    have hQ : (∑ j : Fin m, ∑ t ∈ T j, g_inv (s - t) * (h y t : ℚ)) =
        (a y s : ℚ) - ∑ t ∈ T₀, g_inv (s - t) * (h w t : ℚ) := by
      have hT0_eq : ∑ t ∈ T₀, g_inv (s - t) * (h w t : ℚ) =
          ∑ t ∈ T₀, g_inv (s - t) * (h y t : ℚ) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2 y hy]
      have hdisj_bi : Disjoint (Finset.univ.biUnion T) T₀ :=
        Finset.disjoint_left.mpr fun t ht ht0 ↦ by
          obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp ht
          exact Finset.disjoint_left.mp (hT_disj_T0 j) htj ht0
      have huniv : Finset.univ.biUnion T ∪ T₀ = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        rcases hT_part t with ht0 | ⟨j, htj⟩ <;> [exact Or.inr ht0; exact Or.inl ⟨j, htj⟩]
      rw [ha_rec y s, hT0_eq, ← Finset.sum_biUnion (fun i _ j _ hij ↦ hT_disj hij),
        ← huniv, Finset.sum_union hdisj_bi]; ring
    dsimp only [a0]; exact_mod_cast hQ
  have htilde_stab : ∀ j s, L j ≤ funcStabilizer (tilde_a j s) := fun j s l hl x ↦ by
    have hiff : x + l - w ∈ Λ' ↔ x - w ∈ Λ' := by
      rw [show x + l - w = (x - w) + l by abel]
      exact ⟨fun h1 ↦ by simpa using Λ'.sub_mem h1 (hL_le j hl),
        fun h1 ↦ Λ'.add_mem h1 (hL_le j hl)⟩
    dsimp only [tilde_a]; by_cases hx : x - w ∈ Λ'
    · simp only [hx, hiff.mpr hx, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [hh_per_L j t ht x hx l hl]
    · simp only [hx, mt hiff.mp hx, ↓reduceIte]
  have htilde_fin : ∀ j s, (Set.range (tilde_a j s)).Finite := fun j s ↦ by
    let vals : Finset ℝ := insert 0 <|
      (Fintype.piFinset (fun _ : ZMod p ↦ ({0, 1} : Finset ℤ))).image fun φ ↦
        ((∑ t ∈ T j, g_inv (s - t) * (φ t : ℚ) : ℚ) : ℝ)
    refine vals.finite_toSet.subset fun _ ⟨x, hx_eq⟩ ↦ hx_eq ▸ ?_
    dsimp only [tilde_a]; split_ifs
    · refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨fun t ↦ h x t, Fintype.mem_piFinset.mpr fun t ↦ by
          rcases hh01 x t with h' | h'
          · exact Finset.mem_insert.mpr (Or.inl h')
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h')), rfl⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self 0 _)
  have hΓs_ex : ∀ s : ZMod p, ∃ Γs : AddSubgroup (Fin 2 → ℤ), Γs ≤ Λ' ∧ Γs.FiniteIndex ∧
      ∀ (j : Fin m) (x y : Fin 2 → ℤ), x - y ∈ Γs →
        (tilde_a j s x : UnitAddCircle) = (tilde_a j s y : UnitAddCircle) := fun s ↦ by
    let gs : Fin m → (Fin 2 → ℤ) → UnitAddCircle := fun j x ↦ (tilde_a j s x : UnitAddCircle)
    let rhs : (Fin 2 → ℤ) → UnitAddCircle :=
      fun x ↦ ((if x - w ∈ Λ' then -a0 s else 0 : ℝ) : UnitAddCircle)
    have hsum_mod : (∑ j : Fin m, gs j) = rhs := funext fun x ↦ by
      rw [Finset.sum_apply]
      have hmk : (∑ j : Fin m, (tilde_a j s x : UnitAddCircle)) =
          ((∑ j : Fin m, tilde_a j s x : ℝ) : UnitAddCircle) :=
        (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (fun j ↦ tilde_a j s x) Finset.univ).symm
      change (∑ j : Fin m, (tilde_a j s x : UnitAddCircle)) = rhs x
      rw [hmk]
      by_cases hx : x - w ∈ Λ'
      · simp only [rhs, hx, ↓reduceIte]
        exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨a x s, by rw [hpart_sum x hx s]; simp⟩
      · simp [tilde_a, rhs, hx]
    have hrhs_poly : IsAnyPolyMapRel Λ' rhs := isAnyPolyMapRel_iff.mpr ⟨0, fun l hl ↦ by
      ext x; simp only [discreteDeriv_apply, Pi.zero_apply, rhs]
      have hiff : x - l - w ∈ Λ' ↔ x - w ∈ Λ' := by
        rw [show x - l - w = (x - w) - l by abel]
        exact ⟨fun h1 ↦ by simpa using Λ'.add_mem h1 hl, fun h1 ↦ Λ'.sub_mem h1 hl⟩
      by_cases hx : x - w ∈ Λ' <;> simp [hx, hiff.mpr, mt hiff.mp]⟩
    have hpw : ∀ i j : Fin m, i < j →
        (funcStabilizer (gs i) ⊔ funcStabilizer (gs j)).FiniteIndex := fun i j hij ↦ by
      have hle : ∀ k : Fin m, L k ≤ funcStabilizer (gs k) := fun k l hl x ↦
        congrArg (fun r : ℝ ↦ (r : UnitAddCircle)) (htilde_stab k s hl x)
      have _ : (L i ⊔ L j : AddSubgroup (Fin 2 → ℤ)).FiniteIndex :=
        finiteIndex_sup_of_realSpan_ne (hL_rank_span i).1 (hL_rank_span j).1
          (by rw [(hL_rank_span i).2, (hL_rank_span j).2]; exact fun h ↦ hij.ne (hV_inj h))
      exact AddSubgroup.finiteIndex_of_le (sup_le_sup (hle i) (hle j))
    obtain ⟨hΓ₀_fin, hpoly₀⟩ :=
      stabilizers_polynomials_finiteIndex hsum_mod hrhs_poly hΛ'_fin hpw
    let Γ₀ : AddSubgroup (Fin 2 → ℤ) := stabilizerPairwiseInf gs Λ'
    have hΓ₀_le_Λ' : Γ₀ ≤ Λ' := fun _ hv ↦ (mem_stabilizerPairwiseInf_iff.mp hv).2
    have hper_coset : ∀ (j : Fin m) (u₀ : Fin 2 → ℤ), IsPeriodicOnCoset Γ₀ u₀ (gs j) :=
      fun j u₀ ↦ by
      obtain ⟨r, hr⟩ := isAnyPolyMapRel_iff.mp (hpoly₀ j)
      exact (@weyl_equidistribution_zd 2 Γ₀ hΓ₀_fin r (gs j) hr u₀).resolve_left
        (not_isEquidistributedOnCoset_of_finite_range u₀ (htilde_fin j s))
    have _ : Finite ((Fin 2 → ℤ) ⧸ Γ₀) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ₀_fin
    let _ : Fintype ((Fin 2 → ℤ) ⧸ Γ₀) := Fintype.ofFinite ((Fin 2 → ℤ) ⧸ Γ₀)
    choose K _ hK_fin hK_per using fun (p : Fin m × ((Fin 2 → ℤ) ⧸ Γ₀)) ↦
      isPeriodicOnCoset_iff.mp (hper_coset p.1 (Quotient.out p.2))
    let Γs : AddSubgroup (Fin 2 → ℤ) := Γ₀ ⊓ ⨅ p : Fin m × ((Fin 2 → ℤ) ⧸ Γ₀), K p
    have hΓs_fin : Γs.FiniteIndex := by
      have _ : Γ₀.FiniteIndex := hΓ₀_fin
      have _ : (⨅ p : Fin m × ((Fin 2 → ℤ) ⧸ Γ₀), K p).FiniteIndex :=
        AddSubgroup.finiteIndex_iInf hK_fin
      exact inferInstance
    refine ⟨Γs, inf_le_left.trans hΓ₀_le_Λ', hΓs_fin, fun j x y hxy ↦ ?_⟩
    let q : (Fin 2 → ℤ) ⧸ Γ₀ := QuotientAddGroup.mk y
    have hyq : y - Quotient.out q ∈ Γ₀ :=
      QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q).symm
    simpa [add_sub_cancel] using
      hK_per (j, q) y hyq (x - y) ((AddSubgroup.mem_iInf.mp hxy.2) (j, q))
  choose Γs _ hΓs_fin hΓs_mod using hΓs_ex
  let Γ₁ : AddSubgroup (Fin 2 → ℤ) := Λ' ⊓ ⨅ s : ZMod p, Γs s
  have hΓ₁_fin : Γ₁.FiniteIndex := by
    have _ : Λ'.FiniteIndex := hΛ'_fin
    have _ : (⨅ s : ZMod p, Γs s).FiniteIndex := AddSubgroup.finiteIndex_iInf hΓs_fin
    exact inferInstance
  suffices hsub_w' : ∀ w' : Fin 2 → ℤ, w' - w ∈ Λ' →
      ∃ Γw' : AddSubgroup (Fin 2 → ℤ), Γw' ≤ Γ₁ ∧ Γw'.FiniteIndex ∧
        ∀ (s : ZMod p) (z' : Fin 2 → ℤ), z' - w' ∈ Γ₁ →
          IsKPeriodicOnCoset 1 Γw' z' (fun x ↦ a x s) by
    obtain ⟨Γw, hΓw_le, hΓw_fin, hΓw_per⟩ :=
      exists_finiteIndex_of_per_subcoset (Λ₁ := Γ₁) (Λ₂ := Λ') hΓ₁_fin w hsub_w'
    exact ⟨Γw, hΓw_le.trans inf_le_left, hΓw_fin, hΓw_per⟩
  intro w' hw'w
  have hint_diff : ∀ (j : Fin m) (x : Fin 2 → ℤ), x - w' ∈ Γ₁ → ∀ s : ZMod p,
      ∃ k : ℤ, (k : ℝ) = tilde_a j s x - tilde_a j s w' := fun j x hx s ↦ by
    have hmod := hΓs_mod s j x w' ((AddSubgroup.mem_iInf.mp hx.2) s)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hmod.symm)
    rw [zsmul_eq_mul, mul_one] at hk; exact ⟨k, by linarith⟩
  let b : Fin m → (Fin 2 → ℤ) → ZMod p → ℤ := fun j x s ↦
    if hx : x - w' ∈ Γ₁ then (hint_diff j x hx s).choose else 0
  have hb_real : ∀ j x, x - w' ∈ Γ₁ → ∀ s, (b j x s : ℝ) = tilde_a j s x - tilde_a j s w' :=
    fun j x hx s ↦ by simp only [b, hx, ↓reduceDIte]; exact (hint_diff j x hx s).choose_spec
  let L' : Fin m → AddSubgroup (Fin 2 → ℤ) := fun j ↦ L j ⊓ Γ₁
  have hL'_rank : ∀ j, Module.rank ℤ (L' j) = (1 : Cardinal) := fun j ↦ by
    dsimp only [L']; rw [rank_inf_finiteIndex (L j) hΓ₁_fin, (hL_rank_span j).1]
  have hL'_span : Pairwise fun i j : Fin m ↦ realSpan (L' i) ≠ realSpan (L' j) := fun i j hij ↦ by
    dsimp only [L']
    rw [realSpan_eq_of_le_of_rank_one inf_le_left (hL'_rank i) (hL_rank_span i).1,
      realSpan_eq_of_le_of_rank_one inf_le_left (hL'_rank j) (hL_rank_span j).1,
      (hL_rank_span i).2, (hL_rank_span j).2]
    exact fun h ↦ hij (hV_inj h)
  have hxw_of_Γ₁ : ∀ x, x - w' ∈ Γ₁ → x - w ∈ Λ' := fun x hx ↦ by
    rw [show x - w = (x - w') + (w' - w) by abel]; exact Λ'.add_mem hx.1 hw'w
  have hb_bdd : ∃ B : ℕ, ∀ j x s, |b j x s| ≤ (B : ℤ) := by
    let allVals : Finset ℝ := Finset.univ.biUnion fun j : Fin m ↦
      Finset.univ.biUnion fun s : ZMod p ↦ (htilde_fin j s).toFinset
    let Mreal : ℝ := allVals.sup' ⟨tilde_a ⟨0, by omega⟩ 0 0, Finset.mem_biUnion.mpr
      ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        (htilde_fin ⟨0, by omega⟩ 0).mem_toFinset.mpr ⟨0, rfl⟩⟩⟩⟩ fun r ↦ |r|
    obtain ⟨B, hB⟩ := exists_nat_gt (2 * Mreal)
    refine ⟨B, fun j x s ↦ ?_⟩
    by_cases hx : x - w' ∈ Γ₁
    · have h1 : |tilde_a j s x| ≤ Mreal := Finset.le_sup' (f := fun r ↦ |r|) <|
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_univ _, (htilde_fin j s).mem_toFinset.mpr ⟨x, rfl⟩⟩⟩
      have h2 : |tilde_a j s w'| ≤ Mreal := Finset.le_sup' (f := fun r ↦ |r|) <|
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_univ _, (htilde_fin j s).mem_toFinset.mpr ⟨w', rfl⟩⟩⟩
      exact_mod_cast (by
        rw [hb_real j x hx s]; linarith [abs_sub (tilde_a j s x) (tilde_a j s w')] :
        |(b j x s : ℝ)| ≤ (B : ℝ))
    · simp [b, hx]
  have hb_per : ∀ j s x, x - w' ∈ Γ₁ → ∀ l ∈ L' j, b j (x + l) s = b j x s := fun j s x hx l hl ↦ by
    have hxl : x + l - w' ∈ Γ₁ := by
      rw [show x + l - w' = (x - w') + l by abel]; exact Γ₁.add_mem hx hl.2
    refine Int.cast_injective (α := ℝ) ?_
    rw [hb_real j (x + l) hxl s, hb_real j x hx s, htilde_stab j s hl.1 x]
  have hb_sum : ∀ x, x - w' ∈ Γ₁ → ∀ s : ZMod p, a x s = a w' s + ∑ j : Fin m, b j x s :=
    fun x hx s ↦ Int.cast_injective (α := ℝ) <| by
      push_cast
      rw [Finset.sum_congr rfl fun j _ ↦ hb_real j x hx s, Finset.sum_sub_distrib,
        hpart_sum x (hxw_of_Γ₁ x hx) s, hpart_sum w' hw'w s]; ring
  have hb_conv : ∀ j x, x - w' ∈ Γ₁ → ∀ t : ZMod p,
      ∑ f ∈ F₀, b j x (t - f) = if t ∈ T j then h x t - h w' t else 0 := fun j x hx t ↦ by
    refine Int.cast_injective (α := ℝ) ?_
    have htilde_conv : ∀ y, y - w ∈ Λ' →
        ∑ f ∈ F₀, tilde_a j (t - f) y = if t ∈ T j then (h y t : ℝ) else 0 := fun y hy ↦ by
      simp only [tilde_a, hy, ↓reduceIte]
      have hQ : ∑ f ∈ F₀, ∑ u ∈ T j, g_inv (t - f - u) * (h y u : ℚ) =
          if t ∈ T j then (h y t : ℚ) else 0 := by
        rw [Finset.sum_comm]
        have hterm : ∀ u ∈ T j, ∑ f ∈ F₀, g_inv (t - f - u) * (h y u : ℚ) =
            finsetIndConv F₀ g_inv (t - u) * (h y u : ℚ) := fun u _ ↦ by
          rw [← Finset.sum_mul, finsetIndConv_apply]
          congr 1; exact Finset.sum_congr rfl fun f _ ↦ by congr 1; ring
        rw [Finset.sum_congr rfl hterm]; simp_rw [hg_inv]
        split_ifs with ht
        · rw [Finset.sum_eq_single t
            (fun u _ hut ↦ by simp [Pi.single_eq_of_ne (sub_ne_zero.mpr hut.symm)])
            (fun h' ↦ (h' ht).elim)]; simp
        · exact Finset.sum_eq_zero fun u hu ↦ by
            have hne : t - u ≠ 0 := sub_ne_zero.mpr fun h' ↦ ht (h'.symm ▸ hu)
            simp [Pi.single_eq_of_ne hne]
      split_ifs at hQ ⊢ <;> exact_mod_cast hQ
    rw [Int.cast_sum, Finset.sum_congr rfl fun f _ ↦ hb_real j x hx (t - f),
      Finset.sum_sub_distrib, htilde_conv x (hxw_of_Γ₁ x hx), htilde_conv w' hw'w]
    split_ifs <;> push_cast <;> ring
  exact lift_from_integer_decomp hF₀_ne hF₀_proper (fun _ _ ↦ rfl) hh01 hΓ₁_fin w' hm2
    hT_disj (fun _ ↦ inf_le_right) hL'_rank hL'_span
    (fun j t ht x hx l hl ↦ hh_per_L j t ht x (hxw_of_Γ₁ x hx) l hl.1)
    hb_bdd hb_per hb_sum hb_conv

/-- **Prime-Torsion Lifting Theorem (piecewise `1`-periodicity form)**:
for a prime `p`, nonempty proper `F₀ ⊂ ZMod p`, and `A ⊆ (Fin 2 → ℤ) × ZMod p`, if the fiberwise
convolution `h x t = ∑ f ∈ F₀, 1_A (x, t - f)` takes values in `{0, 1}` and is `1`-periodic on
every coset of a finite-index subgroup `Λ ≤ ℤ²` for each `t : ZMod p`, then `A` is piecewise
`1`-periodic in `(Fin 2 → ℤ) × ZMod p`. -/
theorem piecewise_periodic_of_conv_zmod_prime {p : ℕ} [Fact p.Prime]
    {F₀ : Finset (ZMod p)} (hF₀_ne : F₀.Nonempty) (hF₀_proper : F₀ ≠ Finset.univ)
    {A : Set ((Fin 2 → ℤ) × ZMod p)}
    (hh01 : ∀ (x : Fin 2 → ℤ) (t : ZMod p),
      (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 0 ∨
      (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 1)
    (hΛ : ∃ Λ : AddSubgroup (Fin 2 → ℤ), Λ.FiniteIndex ∧
      ∀ (t : ZMod p) (u : Fin 2 → ℤ), IsKPeriodicOnCoset 1 Λ u
        (fun x ↦ ∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f))) :
    IsPiecewiseKPeriodic 1 A := by
  obtain ⟨Γ, hΓ_fin, hΓ_per⟩ :=
    exists_finiteIndex_isKPeriodicOnCoset_of_conv_zmod_prime hF₀_ne hF₀_proper hh01 hΛ
  let Γ_prod : AddSubgroup ((Fin 2 → ℤ) × ZMod p) := Γ.prod ⊥
  have hΓ_prod_fin : Γ_prod.FiniteIndex := by
    have _ : Finite ((Fin 2 → ℤ) ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ_fin
    let φ : ((Fin 2 → ℤ) ⧸ Γ) × ZMod p → ((Fin 2 → ℤ) × ZMod p) ⧸ Γ_prod :=
      fun q ↦ QuotientAddGroup.mk (Quotient.out q.1, q.2)
    refine AddSubgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective φ fun q ↦ ?_)
    obtain ⟨⟨x, s⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨(QuotientAddGroup.mk x, s), QuotientAddGroup.eq_iff_sub_mem.mpr
      ⟨QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _), by simp⟩⟩
  refine isPiecewiseKPeriodic_of_indicator_isKPeriodicOnCoset hΓ_prod_fin fun ⟨u, s⟩ ↦ ?_
  obtain ⟨L, hLΓ, hLrank, hLper⟩ := isKPeriodicOnCoset_iff.mp (hΓ_per s u)
  let L_prod : AddSubgroup ((Fin 2 → ℤ) × ZMod p) := L.prod ⊥
  have hL_prod_rank : ((1 : ℕ) : Cardinal) ≤ Module.rank ℤ L_prod := by
    let e : L ≃ₗ[ℤ] L_prod :=
      { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.2, rfl⟩⟩, invFun := fun y ↦ ⟨y.1.1, y.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, t⟩, _, ht⟩ ↦ by have ht0 : t = 0 := ht; subst ht0; rfl
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    rw [← e.rank_eq]; exact hLrank
  refine isKPeriodicOnCoset_iff.mpr
    ⟨L_prod, fun _ ⟨hx, ht⟩ ↦ ⟨hLΓ hx, ht⟩, hL_prod_rank, fun ⟨x, t⟩ hxt ⟨l, r⟩ hlr ↦ ?_⟩
  have ht_eq : t = s := sub_eq_zero.mp hxt.2; have hr_eq : r = 0 := hlr.2; subst ht_eq hr_eq
  have hcast : ∀ y : (Fin 2 → ℤ) × ZMod p,
      Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℝ) y =
      ((Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) y : ℤ) : ℝ) := fun y ↦ by
    by_cases hy : y ∈ A <;> simp [hy]
  change Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℝ) (x + l, t + 0) = _
  rw [add_zero, hcast, hcast]; exact_mod_cast hLper x hxt.1 l hlr.1

end MainLifting

end Papers.arxiv_2301_11255
