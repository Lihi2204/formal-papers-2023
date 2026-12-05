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
public import Papers.arxiv_2301_11255.TorsionLiftAvg
public import Papers.arxiv_2301_11255.WeylAction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2301_11255.BrotherTiles
import Papers.arxiv_2301_11255.CountableAbelian

/-!
# Core Prime-Torsion Lifting from Integer Periodic Decompositions

Formalizes the averaging, density-`1` rigidity, and sign-locking contradiction steps for
Theorem 8.3 of Tom Meyerovitch, Shrey Sanadhya, and Yaar
Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis
2024:13).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`), Section 8.4
(lines 1397–1411), `\label{thm:tiling_Z2_times_prime}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

section CoreLifting

/-- Core prime-torsion lifting step: given a bounded integer-valued periodic decomposition of the
fiber indicators of `A ⊆ (Fin 2 → ℤ) × ZMod p` on a coset `w' + Γ₁` along `m ≥ 2` rank-`1`
subgroups with pairwise distinct real spans whose fiberwise `F₀`-convolutions localize to pairwise
disjoint sets `T j ⊆ ZMod p`, every fiber indicator `1_A(·, s)` is `1`-periodic on every coset
of a finite-index subgroup `Γ_out ≤ Γ₁` contained in `w' + Γ₁`. -/
theorem lift_from_integer_decomp {p : ℕ} [Fact p.Prime]
    {F₀ : Finset (ZMod p)} (hF₀_ne : F₀.Nonempty) (hF₀_proper : F₀ ≠ Finset.univ)
    {A : Set ((Fin 2 → ℤ) × ZMod p)} {h : (Fin 2 → ℤ) → ZMod p → ℤ}
    (hh_def : ∀ x t, h x t =
      ∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f))
    (hh01 : ∀ x t, h x t = 0 ∨ h x t = 1)
    {Γ₁ : AddSubgroup (Fin 2 → ℤ)} (hΓ₁ : Γ₁.FiniteIndex) (w' : Fin 2 → ℤ)
    {m : ℕ} (hm : 2 ≤ m)
    {T : Fin m → Finset (ZMod p)} (hT_disj : Pairwise fun i j ↦ Disjoint (T i) (T j))
    {L' : Fin m → AddSubgroup (Fin 2 → ℤ)}
    (hL'_le : ∀ j, L' j ≤ Γ₁) (hL'_rank : ∀ j, Module.rank ℤ (L' j) = (1 : Cardinal))
    (hL'_span : Pairwise fun i j ↦ realSpan (L' i) ≠ realSpan (L' j))
    (hh_per_in : ∀ (j : Fin m) (t : ZMod p), t ∈ T j →
      ∀ x, x - w' ∈ Γ₁ → ∀ l ∈ L' j, h (x + l) t = h x t)
    {b : Fin m → (Fin 2 → ℤ) → ZMod p → ℤ}
    (hb_bdd : ∃ B : ℕ, ∀ j x s, |b j x s| ≤ (B : ℤ))
    (hb_per : ∀ j s x, x - w' ∈ Γ₁ → ∀ l ∈ L' j, b j (x + l) s = b j x s)
    (hb_sum : ∀ x, x - w' ∈ Γ₁ → ∀ s : ZMod p,
      Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, s) =
        Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (w', s) + ∑ j : Fin m, b j x s)
    (hb_conv : ∀ j x, x - w' ∈ Γ₁ → ∀ t : ZMod p,
      ∑ f ∈ F₀, b j x (t - f) = if t ∈ T j then h x t - h w' t else 0) :
    ∃ Γ_out : AddSubgroup (Fin 2 → ℤ), Γ_out ≤ Γ₁ ∧ Γ_out.FiniteIndex ∧
      ∀ (s : ZMod p) (z' : Fin 2 → ℤ), z' - w' ∈ Γ₁ →
        IsKPeriodicOnCoset 1 Γ_out z'
          (fun x ↦ Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, s)) := by
  classical
  let a : (Fin 2 → ℤ) → ZMod p → ℤ := fun x s ↦
    Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, s)
  have ha_sum : ∀ x, x - w' ∈ Γ₁ → ∀ s, a x s = a w' s + ∑ j : Fin m, b j x s := hb_sum
  have ha01 : ∀ x s, a x s = 0 ∨ a x s = 1 := fun x s ↦ by
    dsimp only [a]; by_cases hx : (x, s) ∈ A <;> simp [hx]
  have ha_bd : ∀ x s, (0 : ℝ) ≤ (a x s : ℝ) ∧ (a x s : ℝ) ≤ 1 := fun x s ↦ by
    rcases ha01 x s with h' | h' <;> simp [h']
  have hh_bd : ∀ x t, (0 : ℝ) ≤ (h x t : ℝ) ∧ (h x t : ℝ) ≤ 1 := fun x t ↦ by
    rcases hh01 x t with h' | h' <;> simp [h']
  obtain ⟨B, hB⟩ := hb_bdd
  have hB_R : ∀ j x s, |(b j x s : ℝ)| ≤ (B : ℝ) := fun j x s ↦ by exact_mod_cast hB j x s
  obtain ⟨g_inv, hg_inv, _⟩ := exists_conv_inv_zmod_prime hF₀_ne hF₀_proper
  -- Step 2: Build `Γ₃`, cyclic generators `q k ∈ Γ₃`, coordinates `coord k`, and `Γ₄`
  choose v hvL hv0 using fun j : Fin m ↦ exists_ne_zero_of_rank_one (hL'_rank j)
  have hv_span : ∀ j : Fin m, realSpan (AddSubgroup.zmultiples (v j)) = realSpan (L' j) := fun j ↦
    realSpan_eq_of_le_of_rank_one (AddSubgroup.zmultiples_le.mpr (hvL j))
      (rank_zmultiples_eq_one (hv0 j)) (hL'_rank j)
  let Γ₃ : AddSubgroup (Fin 2 → ℤ) :=
    Γ₁ ⊓ ⨅ (j : Fin m) (k : Fin m) (_ : k ≠ j), (L' k ⊔ AddSubgroup.zmultiples (v j))
  have hΓ₃_fin : Γ₃.FiniteIndex := by
    have _ : Γ₁.FiniteIndex := hΓ₁
    have _ : (⨅ (j : Fin m) (k : Fin m) (_ : k ≠ j),
        (L' k ⊔ AddSubgroup.zmultiples (v j))).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf fun j ↦ AddSubgroup.finiteIndex_iInf fun k ↦
        finiteIndex_iInf_prop fun hkj ↦ finiteIndex_sup_of_realSpan_ne (hL'_rank k)
          (rank_zmultiples_eq_one (hv0 j)) (by rw [hv_span j]; exact hL'_span hkj)
    exact inferInstance
  have hΓ₃_le_Γ₁ : Γ₃ ≤ Γ₁ := inf_le_left
  have hΓ₃_le_sup : ∀ j k : Fin m, k ≠ j → Γ₃ ≤ L' k ⊔ AddSubgroup.zmultiples (v j) :=
    fun j k hkj ↦ inf_le_right.trans <| (iInf_le _ j).trans <| (iInf_le _ k).trans (iInf_le _ hkj)
  have hcyclic : ∀ k : Fin m, ∃ (q : Fin 2 → ℤ) (hq : q ∈ Γ₃) (coord : Γ₃ →+ ℤ),
      coord ⟨q, hq⟩ = 1 ∧ (∀ γ : Γ₃, γ.1 - coord γ • q ∈ L' k ⊓ Γ₃) ∧
      (∀ γ : Γ₃, coord γ = 0 ↔ γ.1 ∈ L' k) := fun k ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, j ≠ k := by
      by_cases hk0 : k.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hv_not : intToRealVec (v j₀) ∉ realSpan (L' k) := fun hmem ↦
      hL'_span hj₀ <| (hv_span j₀).symm.trans <| by
        rw [realSpan_eq_span_singleton (rank_zmultiples_eq_one (hv0 j₀))
          (AddSubgroup.mem_zmultiples (v j₀)) (hv0 j₀)]
        exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ h ↦ h ▸ hmem)
          (by rw [finrank_span_singleton (mt (intToRealVec_eq_zero_iff (v j₀)).mp (hv0 j₀)),
            finrank_realSpan_eq_one (hL'_rank k)])
    exact exists_cyclic_quotient_coord hΓ₃_fin hv_not (hΓ₃_le_sup j₀ k hj₀.symm)
  choose q hq_mem coord hcoord_q hcoord_sub hcoord_ker using hcyclic
  have hqd_ex : ∀ (k j : Fin m), k ≠ j →
      ∃ (ℓ : Fin 2 → ℤ) (d : ℤ), ℓ ∈ L' k ∧ d ≠ 0 ∧ q k = ℓ + d • v j := fun k j hkj ↦ by
    obtain ⟨ℓ, hℓ, _, ⟨d, rfl⟩, hq_eq⟩ := AddSubgroup.mem_sup.mp (hΓ₃_le_sup j k hkj (hq_mem k))
    dsimp only at hq_eq
    refine ⟨ℓ, d, hℓ, fun hd0 ↦ ?_, hq_eq.symm⟩
    have hqL : q k ∈ L' k := by simp only [hd0, zero_smul, add_zero] at hq_eq; exact hq_eq ▸ hℓ
    have h0 := (hcoord_ker k ⟨q k, hq_mem k⟩).mpr hqL; rw [hcoord_q k] at h0; omega
  let ℓ_kj : Fin m → Fin m → (Fin 2 → ℤ) := fun k j ↦
    if hkj : k ≠ j then (hqd_ex k j hkj).choose else 0
  let d_kj : Fin m → Fin m → ℤ := fun k j ↦
    if hkj : k ≠ j then (hqd_ex k j hkj).choose_spec.choose else 1
  have hℓ_mem : ∀ k j, k ≠ j → ℓ_kj k j ∈ L' k := fun k j hkj ↦ by
    dsimp only [ℓ_kj]; rw [dite_eq_left_of_eq_true (eq_true hkj)]
    exact (hqd_ex k j hkj).choose_spec.choose_spec.1
  have hd_ne : ∀ k j, k ≠ j → d_kj k j ≠ 0 := fun k j hkj ↦ by
    dsimp only [d_kj]; rw [dite_eq_left_of_eq_true (eq_true hkj)]
    exact (hqd_ex k j hkj).choose_spec.choose_spec.2.1
  have hq_decomp : ∀ k j, k ≠ j → q k = ℓ_kj k j + d_kj k j • v j := fun k j hkj ↦ by
    dsimp only [ℓ_kj, d_kj]; simp only [dite_eq_left_of_eq_true (eq_true hkj)]
    exact (hqd_ex k j hkj).choose_spec.choose_spec.2.2
  have _ : Γ₃.FiniteIndex := hΓ₃_fin
  let D₀ : ℕ := Γ₃.index
  have hD₀_pos : 1 ≤ D₀ := Nat.pos_of_ne_zero Γ₃.index_ne_zero
  have hD₀_mem : ∀ x : Fin 2 → ℤ, (D₀ : ℤ) • x ∈ Γ₃ := fun x ↦ by
    rw [natCast_zsmul]; exact AddSubgroup.nsmul_index_mem _ _
  let D : ℕ := (Finset.univ.sup fun p : Fin m × Fin m ↦ (d_kj p.1 p.2).natAbs) + 1
  have hd_le_D : ∀ k j : Fin m, (d_kj k j).natAbs ≤ D := fun k j ↦
    (Finset.le_sup (f := fun p : Fin m × Fin m ↦ (d_kj p.1 p.2).natAbs)
      (Finset.mem_univ (k, j))).trans (Nat.le_succ _)
  let Γ₄ : AddSubgroup (Fin 2 → ℤ) :=
    Γ₃ ⊓ ⨅ (j : Fin m) (k : Fin m) (_ : j < k), ((L' j ⊓ Γ₃) ⊔ (L' k ⊓ Γ₃))
  have hΓ₄_fin : Γ₄.FiniteIndex := by
    have _ : Γ₃.FiniteIndex := hΓ₃_fin
    have _ : (⨅ (j : Fin m) (k : Fin m) (_ : j < k),
        ((L' j ⊓ Γ₃) ⊔ (L' k ⊓ Γ₃))).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf fun j ↦ AddSubgroup.finiteIndex_iInf fun k ↦
        finiteIndex_iInf_prop fun hjk ↦ by
          have h1 := finiteIndex_sup_inf_left
            (finiteIndex_sup_of_realSpan_ne (hL'_rank j) (hL'_rank k) (hL'_span hjk.ne)) hΓ₃_fin
          rw [sup_comm] at h1
          simpa only [sup_comm] using finiteIndex_sup_inf_left h1 hΓ₃_fin
    exact inferInstance
  have hΓ₄_le_Γ₃ : Γ₄ ≤ Γ₃ := inf_le_left
  have hΓ₄_le_pair : ∀ j k : Fin m, j ≠ k → Γ₄ ≤ (L' j ⊓ Γ₃) ⊔ (L' k ⊓ Γ₃) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact inf_le_right.trans <| (iInf_le _ j).trans <| (iInf_le _ k).trans (iInf_le _ hlt)
    · rw [sup_comm]
      exact inf_le_right.trans <| (iInf_le _ k).trans <| (iInf_le _ j).trans (iInf_le _ hgt)
  refine ⟨Γ₄, hΓ₄_le_Γ₃.trans hΓ₃_le_Γ₁, hΓ₄_fin, fun s_target z hz_Γ₁ ↦ ?_⟩
  have hmem_Γ₁ : ∀ x, x - z ∈ Γ₃ → x - w' ∈ Γ₁ := fun x hx ↦ by
    rw [show x - w' = (x - z) + (z - w') by abel]; exact Γ₁.add_mem (hΓ₃_le_Γ₁ hx) hz_Γ₁
  have hshift_Γ₁ : ∀ x, x - z ∈ Γ₃ → ∀ (j : Fin m) (n : ℤ), x + n • v j - w' ∈ Γ₁ :=
    fun x hx j n ↦ by
      rw [show x + n • v j - w' = (x - w') + n • v j by abel]
      exact Γ₁.add_mem (hmem_Γ₁ x hx) (Γ₁.zsmul_mem (hL'_le j (hvL j)) n)
  have hq_coset : ∀ (k : Fin m) (n : ℤ), z + n • q k - z ∈ Γ₃ := fun k n ↦ by
    rw [add_sub_cancel_left]; exact Γ₃.zsmul_mem (hq_mem k) n
  -- Sequential compactness for symmetric Cesàro averages along `v j` on `z + Γ₃`
  let Idx := (Fin m × {x : Fin 2 → ℤ // x - z ∈ Γ₃} × ZMod p) ⊕
    (Fin m × Fin m × {x : Fin 2 → ℤ // x - z ∈ Γ₃} × ZMod p)
  let seq : ℕ → Idx → ℝ := fun r idx ↦ match idx with
    | Sum.inl ⟨j, x, s⟩ => symAvg (r + 1) (fun n ↦ (a (x.1 + n • v j) s : ℝ))
    | Sum.inr ⟨j, k, x, s⟩ => symAvg (r + 1) (fun n ↦ (b k (x.1 + n • v j) s : ℝ))
  let box : Idx → Set ℝ := fun
    | Sum.inl _ => Set.Icc (0 : ℝ) 1
    | Sum.inr _ => Set.Icc (-(B : ℝ)) (B : ℝ)
  have hbox_cpt : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun
    | Sum.inl _ => isCompact_Icc
    | Sum.inr _ => isCompact_Icc
  obtain ⟨limPt, hlimPt_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hbox_cpt.isSeqCompact (x := seq) fun r idx _ ↦ by
      cases idx with
      | inl _ => exact symAvg_mem_Icc fun _ ↦ ha_bd _ _
      | inr _ => exact symAvg_mem_Icc fun _ ↦ abs_le.mp (hB_R _ _ _)
  let N : ℕ → ℕ := fun r ↦ ψ r + 1
  have hN_top : Tendsto N atTop atTop := (tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop
  let bar_a : Fin m → (Fin 2 → ℤ) → ZMod p → ℝ := fun j x s ↦
    if hx : x - z ∈ Γ₃ then limPt (Sum.inl ⟨j, ⟨x, hx⟩, s⟩) else 0
  let bar_b : Fin m → Fin m → (Fin 2 → ℤ) → ZMod p → ℝ := fun j k x s ↦
    if hx : x - z ∈ Γ₃ then limPt (Sum.inr ⟨j, k, ⟨x, hx⟩, s⟩) else 0
  have hlim_a : ∀ j x, x - z ∈ Γ₃ → ∀ s,
      Tendsto (fun r ↦ symAvg (N r) (fun n ↦ (a (x + n • v j) s : ℝ)))
        atTop (nhds (bar_a j x s)) :=
    fun j x hx s ↦ by simp only [bar_a, hx, ↓reduceDIte]; exact (tendsto_pi_nhds.mp hψ_lim) _
  have hlim_b : ∀ j k x, x - z ∈ Γ₃ → ∀ s,
      Tendsto (fun r ↦ symAvg (N r) (fun n ↦ (b k (x + n • v j) s : ℝ))) atTop
        (nhds (bar_b j k x s)) :=
    fun j k x hx s ↦ by simp only [bar_b, hx, ↓reduceDIte]; exact (tendsto_pi_nhds.mp hψ_lim) _
  have hbar_a_bd : ∀ j x, x - z ∈ Γ₃ → ∀ s, 0 ≤ bar_a j x s ∧ bar_a j x s ≤ 1 := fun j x hx s ↦ by
    simp only [bar_a, hx, ↓reduceDIte]
    exact hlimPt_mem (Sum.inl ⟨j, ⟨x, hx⟩, s⟩) (Set.mem_univ _)
  have hbar_b_diag : ∀ j x, x - z ∈ Γ₃ → ∀ s, bar_b j j x s = (b j x s : ℝ) := fun j x hx s ↦
    tendsto_nhds_unique (hlim_b j j x hx s) <| tendsto_const_nhds.congr fun r ↦ by
      rw [← symAvg_const (N r) (b j x s : ℝ)]; congr 1; ext n
      rw [hb_per j s x (hmem_Γ₁ x hx) (n • v j) ((L' j).zsmul_mem (hvL j) n)]
  have hbar_b_const : ∀ j k : Fin m, k ≠ j → ∀ x, x - z ∈ Γ₃ → ∀ s,
      bar_b j k x s = bar_b j k z s := fun j k hkj x hx s ↦ by
    obtain ⟨ℓ, hℓ, _, ⟨t, rfl⟩, hxz⟩ := AddSubgroup.mem_sup.mp (hΓ₃_le_sup j k hkj hx)
    dsimp only at hxz
    have hpt : ∀ n : ℤ, (b k (x + n • v j) s : ℝ) = (b k (z + (n + t) • v j) s : ℝ) := fun n ↦ by
      rw [show x + n • v j = (z + (n + t) • v j) + ℓ by
        rw [show x = z + (ℓ + t • v j) by rw [hxz]; abel, add_smul]; abel,
        hb_per k s _ (hshift_Γ₁ z (by simp) j (n + t)) ℓ hℓ]
    exact tendsto_nhds_unique (hlim_b j k x hx s) <|
      (tendsto_symAvg_shift hN_top (fun _ ↦ hB_R _ _ _) (hlim_b j k z (by simp) s) t).congr
        fun r ↦ by simp_rw [hpt]
  let Cconst : Fin m → ZMod p → ℝ := fun j s ↦
    (a w' s : ℝ) + ∑ k ∈ Finset.univ.erase j, bar_b j k z s
  have hbar_a_eq : ∀ j x, x - z ∈ Γ₃ → ∀ s, bar_a j x s = Cconst j s + (b j x s : ℝ) :=
    fun j x hx s ↦ by
      have heq := tendsto_nhds_unique (hlim_a j x hx s) <|
        ((tendsto_const_nhds (x := (a w' s : ℝ))).add
          (tendsto_finsetSum Finset.univ fun k _ ↦ hlim_b j k x hx s)).congr fun r ↦ by
            have hpt : ∀ n : ℤ, (a (x + n • v j) s : ℝ) =
                (a w' s : ℝ) + ∑ k : Fin m, (b k (x + n • v j) s : ℝ) := fun n ↦ by
              exact_mod_cast ha_sum (x + n • v j) (hshift_Γ₁ x hx j n) s
            simp_rw [hpt, symAvg_add, symAvg_const, symAvg_sum]
      rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hbar_b_diag j x hx s,
        Finset.sum_congr rfl fun k hk ↦ hbar_b_const j k (Finset.ne_of_mem_erase hk) x hx s]
      dsimp only [Cconst]; ring
  let bar_h : Fin m → (Fin 2 → ℤ) → ZMod p → ℝ := fun j x t ↦ ∑ f ∈ F₀, bar_a j x (t - f)
  have hlim_h : ∀ j x, x - z ∈ Γ₃ → ∀ t,
      Tendsto (fun r ↦ symAvg (N r) (fun n ↦ (h (x + n • v j) t : ℝ))) atTop
        (nhds (bar_h j x t)) := fun j x hx t ↦
    (tendsto_finsetSum F₀ fun f _ ↦ hlim_a j x hx (t - f)).congr fun r ↦ by
      rw [← symAvg_sum]; congr 1; ext n; exact_mod_cast (hh_def (x + n • v j) t).symm
  have hbar_h_le1 : ∀ j x, x - z ∈ Γ₃ → ∀ t, bar_h j x t ≤ 1 := fun j x hx t ↦
    le_of_tendsto (hlim_h j x hx t) (Eventually.of_forall fun _ ↦
      (symAvg_mem_Icc (a := 0) (b := 1) fun _ ↦ hh_bd _ _).2)
  have hbar_h_const_out : ∀ j t, t ∉ T j → ∀ x, x - z ∈ Γ₃ → bar_h j x t = bar_h j z t :=
    fun j t ht x hx ↦ by
      have hval : ∀ y, y - z ∈ Γ₃ → bar_h j y t = ∑ f ∈ F₀, Cconst j (t - f) := fun y hy ↦ by
        dsimp only [bar_h]
        rw [Finset.sum_congr rfl fun f _ ↦ hbar_a_eq j y hy (t - f), Finset.sum_add_distrib]
        have hZ := hb_conv j y (hmem_Γ₁ y hy) t; simp only [ht, ↓reduceIte] at hZ
        rw [(by exact_mod_cast hZ : (∑ f ∈ F₀, (b j y (t - f) : ℝ)) = 0), add_zero]
      rw [hval x hx, hval z (by simp)]
  -- Active sets `S j` and overlap set `M`
  let S : Fin m → Finset (ZMod p) := fun j ↦
    Finset.univ.filter fun s ↦ ¬ ∀ x y, x - z ∈ Γ₃ → y - z ∈ Γ₃ → b j x s = b j y s
  have hS_spec : ∀ j s, s ∈ S j →
      (∀ x, x - z ∈ Γ₃ → bar_a j x s = 0 ∨ bar_a j x s = 1) ∧
      (∃ x₀, x₀ - z ∈ Γ₃ ∧ bar_a j x₀ s = 0) ∧
      (∃ x₁, x₁ - z ∈ Γ₃ ∧ bar_a j x₁ s = 1) := fun j s hs ↦ by
    have htv := two_values_force_zero_one (Γ₃ := Γ₃) (z := z) (b := fun x ↦ b j x s)
      (C := Cconst j s) (fun x hx ↦ by rw [← hbar_a_eq j x hx s]; exact hbar_a_bd j x hx s)
      (Finset.mem_filter.mp hs).2
    refine ⟨fun x hx ↦ by rw [hbar_a_eq j x hx s]; exact htv.1 x hx, ?_, ?_⟩
    · obtain ⟨x₀, hx₀, h0⟩ := htv.2.1; exact ⟨x₀, hx₀, by rw [hbar_a_eq j x₀ hx₀ s]; exact h0⟩
    · obtain ⟨x₁, hx₁, h1⟩ := htv.2.2; exact ⟨x₁, hx₁, by rw [hbar_a_eq j x₁ hx₁ s]; exact h1⟩
  have hnotS_const_b : ∀ j s, s ∉ S j → ∀ x y, x - z ∈ Γ₃ → y - z ∈ Γ₃ → b j x s = b j y s :=
    fun j s hs ↦ by
      have h : ¬ (¬ ∀ x y, x - z ∈ Γ₃ → y - z ∈ Γ₃ → b j x s = b j y s) :=
        fun h' ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h'⟩)
      push Not at h; exact h
  have hnotS_const_a : ∀ j s, s ∉ S j → ∀ x y, x - z ∈ Γ₃ → y - z ∈ Γ₃ →
      bar_a j x s = bar_a j y s := fun j s hs x y hx hy ↦ by
    rw [hbar_a_eq j x hx s, hbar_a_eq j y hy s, hnotS_const_b j s hs x y hx hy]
  have hbar_a_eq_a_of_unique : ∀ j s', s' ∈ S j → (∀ k : Fin m, k ≠ j → s' ∉ S k) →
      ∀ x, x - z ∈ Γ₃ → bar_a j x s' = (a x s' : ℝ) := fun j s' hs'j huniq x hx ↦ by
    have hdiff : ∀ y, y - z ∈ Γ₃ → (a y s' : ℝ) - bar_a j y s' = (a z s' : ℝ) - bar_a j z s' :=
      fun y hy ↦ by
        have hsplit : ∀ w, w - z ∈ Γ₃ → (a w s' : ℝ) = (a w' s' : ℝ) + (b j w s' : ℝ) +
            ∑ k ∈ Finset.univ.erase j, (b k w s' : ℝ) := fun w hw ↦ by
          have hZ := ha_sum w (hmem_Γ₁ w hw) s'
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hZ
          have hR : (a w s' : ℝ) = (a w' s' : ℝ) + ((b j w s' : ℝ) +
              ∑ k ∈ Finset.univ.erase j, (b k w s' : ℝ)) := by exact_mod_cast hZ
          linarith
        have hsum_eq : ∑ k ∈ Finset.univ.erase j, (b k y s' : ℝ) =
            ∑ k ∈ Finset.univ.erase j, (b k z s' : ℝ) := Finset.sum_congr rfl fun k hk ↦ by
          rw [hnotS_const_b k s' (huniq k (Finset.ne_of_mem_erase hk)) y z hy (by simp)]
        rw [hbar_a_eq j y hy s', hbar_a_eq j z (by simp) s', hsplit y hy, hsplit z (by simp),
          hsum_eq]; ring
    obtain ⟨x₀, hx₀, h0⟩ := (hS_spec j s' hs'j).2.1
    obtain ⟨x₁, hx₁, h1⟩ := (hS_spec j s' hs'j).2.2
    have hd0 : 0 ≤ (a z s' : ℝ) - bar_a j z s' := by
      rw [← hdiff x₀ hx₀, h0]; linarith [(ha_bd x₀ s').1]
    have hd1 : (a z s' : ℝ) - bar_a j z s' ≤ 0 := by
      rw [← hdiff x₁ hx₁, h1]; linarith [(ha_bd x₁ s').2]
    linarith [hdiff x hx]
  -- Step 3: Density-1 Rigidity on `M`
  let M : Finset (ZMod p) := Finset.univ.filter fun s ↦
    ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ s ∈ S j₁ ∧ s ∈ S j₂
  let K_r : ℕ → ℕ := fun r ↦ N r / (D₀ * D)
  let M_r : ℕ → ℕ := fun r ↦ D₀ * K_r r
  have hDD_pos : 1 ≤ D₀ * D := Nat.mul_pos hD₀_pos (by omega)
  have hK_r_top : Tendsto K_r atTop atTop := tendsto_atTop_atTop.mpr fun t ↦ by
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hN_top (t * (D₀ * D))
    exact ⟨R, fun r hr ↦ (Nat.le_div_iff_mul_le hDD_pos).mpr (hR r hr)⟩
  have hM_r_top : Tendsto M_r atTop atTop :=
    (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hD₀_pos) tendsto_id).comp hK_r_top
  have htransfer : ∀ (j k : Fin m), k ≠ j → ∀ f : (Fin 2 → ℤ) → ℝ,
      (∀ x, x - w' ∈ Γ₁ → 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x, x - z ∈ Γ₃ → ∀ l ∈ L' k ⊓ Γ₃, f (x + l) = f x) →
      (∀ x₀, x₀ - z ∈ Γ₃ →
        Tendsto (fun r ↦ symAvg (N r) (fun n ↦ f (x₀ + n • v j))) atTop (nhds 0)) →
      Tendsto (fun r ↦ symAvg (M_r r) (fun n ↦ f (z + n • q k))) atTop (nhds 0) :=
    fun j k hkj f hf_bd hf_per hf_zero ↦ by
      refine tendsto_symAvg_of_residue_classes hD₀_pos hK_r_top
        (fun n ↦ hf_bd _ (hmem_Γ₁ _ (hq_coset k n))) fun r₀ _ ↦ ?_
      let x₀ : Fin 2 → ℤ := z + (r₀ : ℤ) • q k
      let c : ℤ := (D₀ : ℤ) * d_kj k j
      have hfit : ∀ᶠ r in atTop, ∀ u : ℤ, -(K_r r : ℤ) ≤ u → u ≤ (K_r r : ℤ) →
          -(N r : ℤ) ≤ 0 + u * c ∧ 0 + u * c ≤ (N r : ℤ) :=
        Eventually.of_forall fun r u hu1 hu2 ↦ by
          have hc_le : c.natAbs ≤ D₀ * D := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left D₀ (hd_le_D k j)
          have habs : (u * c).natAbs ≤ N r := by
            rw [Int.natAbs_mul]
            exact (Nat.mul_le_mul (by omega : u.natAbs ≤ K_r r) hc_le).trans
              (Nat.div_mul_le_self (N r) (D₀ * D))
          omega
      have hratio : ∃ C : ℝ, ∀ᶠ r in atTop,
          ((2 * N r + 1 : ℕ) : ℝ) ≤ C * ((2 * K_r r + 1 : ℕ) : ℝ) := by
        refine ⟨(2 * (D₀ * D) : ℝ), ?_⟩
        filter_upwards [hK_r_top.eventually_ge_atTop 1] with r hKr1
        have hN_lt : N r < (K_r r + 1) * (D₀ * D) := by
          have := Nat.div_add_mod (N r) (D₀ * D); have := Nat.mod_lt (N r) hDD_pos
          dsimp only [K_r]; nlinarith
        exact_mod_cast (show 2 * N r + 1 ≤ 2 * (D₀ * D) * (2 * K_r r + 1) by nlinarith)
      refine (tendsto_symAvg_affine_zero (fun n ↦ (hf_bd _ (hshift_Γ₁ x₀ (hq_coset k _) j n)).1)
        (hf_zero x₀ (hq_coset k _)) 0 c (mul_ne_zero (by omega) (hd_ne k j hkj))
        hfit hratio).congr fun r ↦ ?_
      congr 1; ext u; rw [zero_add]
      have hpt_eq : x₀ + (u * c) • v j =
          (z + ((r₀ : ℤ) + u * (D₀ : ℤ)) • q k) + (-(u * (D₀ : ℤ))) • ℓ_kj k j := by
        dsimp only [x₀, c]
        rw [add_smul, show (u * (D₀ : ℤ)) • q k =
            (u * (D₀ : ℤ)) • ℓ_kj k j + (u * ((D₀ : ℤ) * d_kj k j)) • v j by
          rw [hq_decomp k j hkj, smul_add, smul_smul, mul_assoc], neg_smul]; abel
      rw [hpt_eq]
      exact hf_per _ (hq_coset k _) _ ⟨(L' k).zsmul_mem (hℓ_mem k j hkj) _, by
        rw [show (-(u * (D₀ : ℤ))) • ℓ_kj k j = (-u) • ((D₀ : ℤ) • ℓ_kj k j) by
          rw [smul_smul]; ring_nf]
        exact Γ₃.zsmul_mem (hD₀_mem _) _⟩
  have hM_const_density : ∀ (j : Fin m) (s₀ : ZMod p), s₀ ∈ M ∩ S j →
      ∃ c_js : ℤ, Tendsto (fun r ↦ symAvg (M_r r)
        (fun n ↦ if b j (z + n • q j) s₀ = c_js then (0 : ℝ) else 1)) atTop (nhds 0) :=
    fun j s₀ hs₀_mem ↦ by
      let M_j : Finset (ZMod p) := M ∩ S j
      let u_j : (Fin 2 → ℤ) → ZMod p → ℝ := fun x s ↦ if s ∈ M_j then bar_a j x s else 0
      let rhs_j : ZMod p → ℝ := fun t ↦ if ∃ s ∈ M_j, t - s ∈ F₀ then 1 else 0
      let Hit_j : Finset (ZMod p) := Finset.univ.filter fun t ↦ ∃ s ∈ M_j, t - s ∈ F₀
      let HitT_j : Finset (ZMod p) := Hit_j.filter fun t ↦ t ∈ T j
      let Extra_j : ZMod p → Finset (ZMod p) := fun t ↦
        Finset.univ.filter fun s' ↦ t - s' ∈ F₀ ∧ s' ∈ S j ∧ s' ∉ M
      have hkey1 : ∀ (j' : Fin m) (t : ZMod p), (∃ s ∈ M ∩ S j', t - s ∈ F₀) →
          ∀ s', t - s' ∈ F₀ → s' ∉ S j' → ∀ x, x - z ∈ Γ₃ → bar_a j' x s' = 0 :=
        fun j' t ⟨s, hs, hts⟩ s' hts' hs' x hx ↦ by
          obtain ⟨x₁, hx₁, h1⟩ := (hS_spec j' s (Finset.mem_inter.mp hs).2).2.2
          have hne : t - s ≠ t - s' := fun h ↦
            hs' ((sub_right_inj.mp h) ▸ (Finset.mem_inter.mp hs).2)
          have hpair : ({t - s, t - s'} : Finset (ZMod p)) ⊆ F₀ := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hts
            · rwa [Finset.mem_singleton.mp hy']
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
            (f := fun f ↦ bar_a j' x₁ (t - f)) fun f _ _ ↦ (hbar_a_bd j' x₁ hx₁ (t - f)).1
          rw [Finset.sum_pair hne, sub_sub_cancel, sub_sub_cancel] at hsum
          have h0 : bar_a j' x₁ s' = 0 := by
            linarith [hbar_h_le1 j' x₁ hx₁ t, (hbar_a_bd j' x₁ hx₁ s').1]
          rw [hnotS_const_a j' s' hs' x x₁ hx hx₁, h0]
      have hkey2 : ∀ (j' : Fin m) (t : ZMod p), (∃ s ∈ M ∩ S j', t - s ∈ F₀) → t ∉ T j' →
          ∀ x, x - z ∈ Γ₃ → bar_h j' x t = 1 := fun j' t ⟨s, hs, hts⟩ ht x hx ↦ by
        obtain ⟨x₁, hx₁, h1⟩ := (hS_spec j' s (Finset.mem_inter.mp hs).2).2.2
        have hge := Finset.single_le_sum (f := fun f ↦ bar_a j' x₁ (t - f))
          (fun f _ ↦ (hbar_a_bd j' x₁ hx₁ (t - f)).1) hts
        rw [sub_sub_cancel, h1] at hge
        have hx₁_eq : bar_h j' x₁ t = 1 := le_antisymm (hbar_h_le1 j' x₁ hx₁ t) hge
        rw [hbar_h_const_out j' t ht x hx, ← hbar_h_const_out j' t ht x₁ hx₁, hx₁_eq]
      have hother_j : ∀ s ∈ M_j, ∃ j' : Fin m, j' ≠ j ∧ s ∈ M ∩ S j' := fun s hs ↦ by
        obtain ⟨j₁, j₂, hj12, hs1, hs2⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2
        by_cases h1 : j₁ = j
        · exact ⟨j₂, hj12.symm ∘ (·.trans h1.symm),
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs).1, hs2⟩⟩
        · exact ⟨j₁, h1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs).1, hs1⟩⟩
      have hlim_h_good : ∀ t ∈ HitT_j,
          Tendsto (fun r ↦ symAvg (M_r r) (fun n ↦ 1 - (h (z + n • q j) t : ℝ))) atTop (nhds 0) :=
        fun t ht ↦ by
          have htT : t ∈ T j := (Finset.mem_filter.mp ht).2
          obtain ⟨s, hs, hts⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          obtain ⟨j', hj', hsj'⟩ := hother_j s hs
          have hbar1 := hkey2 j' t ⟨s, hsj', hts⟩ (Finset.disjoint_left.mp (hT_disj hj'.symm) htT)
          refine htransfer j' j hj'.symm (fun x ↦ 1 - (h x t : ℝ))
            (fun x _ ↦ ⟨by linarith [(hh_bd x t).2], by linarith [(hh_bd x t).1]⟩)
            (fun x hx l hl ↦ by rw [hh_per_in j t htT x (hmem_Γ₁ x hx) l hl.1]) fun x₀ hx₀ ↦ ?_
          have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_h j' x₀ hx₀ t)
          rw [hbar1 x₀ hx₀, sub_self] at hsub
          exact hsub.congr fun r ↦ by rw [symAvg_sub, symAvg_const]
      have hlim_a_good : ∀ t ∈ Hit_j, ∀ s' ∈ Extra_j t,
          Tendsto (fun r ↦ symAvg (M_r r) (fun n ↦ (a (z + n • q j) s' : ℝ))) atTop (nhds 0) :=
        fun t ht s' hs' ↦ by
          obtain ⟨s, hs, hts⟩ := (Finset.mem_filter.mp ht).2
          rcases (Finset.mem_filter.mp hs').2 with ⟨hts', hs'j, hs'M⟩
          obtain ⟨j', hj', hsj'⟩ := hother_j s hs
          have hs'_uniq : ∀ k : Fin m, k ≠ j → s' ∉ S k := fun k hkj hs'k ↦
            hs'M (Finset.mem_filter.mpr ⟨Finset.mem_univ s', j, k, hkj.symm, hs'j, hs'k⟩)
          have hbar0 := hkey1 j' t ⟨s, hsj', hts⟩ s' hts' (hs'_uniq j' hj')
          refine htransfer j' j hj'.symm (fun x ↦ (a x s' : ℝ)) (fun x _ ↦ ha_bd x s')
            (fun x hx l hl ↦ by
              have hxl : x + l - z ∈ Γ₃ := by
                rw [show x + l - z = (x - z) + l by abel]; exact Γ₃.add_mem hx hl.2
              rw [← hbar_a_eq_a_of_unique j s' hs'j hs'_uniq (x + l) hxl,
                ← hbar_a_eq_a_of_unique j s' hs'j hs'_uniq x hx,
                hbar_a_eq j (x + l) hxl s', hbar_a_eq j x hx s',
                hb_per j s' x (hmem_Γ₁ x hx) l hl.1])
            fun x₀ hx₀ ↦ by rw [← hbar0 x₀ hx₀]; exact hlim_a j' x₀ hx₀ s'
      let bad_j : ℤ → ℝ := fun n ↦
        if ∀ t : ZMod p, (∑ f ∈ F₀, u_j (z + n • q j) (t - f)) = rhs_j t then 0 else 1
      let err_j : ℤ → ℝ := fun n ↦
        (∑ t ∈ HitT_j, (1 - (h (z + n • q j) t : ℝ))) +
        ∑ t ∈ Hit_j, ∑ s' ∈ Extra_j t, (a (z + n • q j) s' : ℝ)
      have herr_lim : Tendsto (fun r ↦ symAvg (M_r r) err_j) atTop (nhds 0) := by
        have h1 : Tendsto (fun r ↦ ∑ t ∈ HitT_j, symAvg (M_r r)
            (fun n ↦ 1 - (h (z + n • q j) t : ℝ))) atTop (nhds 0) := by
          simpa using tendsto_finsetSum HitT_j hlim_h_good
        have h2 : Tendsto (fun r ↦ ∑ t ∈ Hit_j, ∑ s' ∈ Extra_j t, symAvg (M_r r)
            (fun n ↦ (a (z + n • q j) s' : ℝ))) atTop (nhds 0) := by
          simpa using tendsto_finsetSum Hit_j fun t ht ↦
            tendsto_finsetSum (Extra_j t) (hlim_a_good t ht)
        have h12 : Tendsto (fun r ↦
            (∑ t ∈ HitT_j, symAvg (M_r r) (fun n ↦ 1 - (h (z + n • q j) t : ℝ))) +
            (∑ t ∈ Hit_j, ∑ s' ∈ Extra_j t, symAvg (M_r r) (fun n ↦ (a (z + n • q j) s' : ℝ))))
            atTop (nhds 0) := by simpa only [add_zero] using h1.add h2
        refine h12.congr fun r ↦ ?_
        dsimp only [err_j]; rw [symAvg_add, symAvg_sum, symAvg_sum]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ (symAvg_sum _ _ _).symm
      have hbad_le_err : ∀ n : ℤ, bad_j n ≤ err_j n := fun n ↦ by
        have hn_Γ₃ : z + n • q j - z ∈ Γ₃ := hq_coset j n
        have h1nn : 0 ≤ ∑ t ∈ HitT_j, (1 - (h (z + n • q j) t : ℝ)) :=
          Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hh_bd (z + n • q j) t).2
        have h2nn : 0 ≤ ∑ t ∈ Hit_j, ∑ s' ∈ Extra_j t, (a (z + n • q j) s' : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (ha_bd _ _).1
        dsimp only [bad_j]; split_ifs with hgood
        · dsimp only [err_j]; linarith
        · push Not at hgood; obtain ⟨t, ht_ne⟩ := hgood
          by_cases ht_hit : ∃ s ∈ M_j, t - s ∈ F₀
          · have htH : t ∈ Hit_j := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_hit⟩
            have hrhs1 : rhs_j t = 1 := by simp [rhs_j, ht_hit]
            have hdecomp : bar_h j (z + n • q j) t =
                (∑ f ∈ F₀, u_j (z + n • q j) (t - f)) +
                ∑ s' ∈ Extra_j t, (a (z + n • q j) s' : ℝ) := by
              have hF_bij : ∑ s' ∈ Extra_j t, (a (z + n • q j) s' : ℝ) =
                  ∑ f ∈ F₀, (bar_a j (z + n • q j) (t - f) - u_j (z + n • q j) (t - f)) := by
                rw [← Finset.sum_image (s := F₀) (g := fun f ↦ t - f)
                  (f := fun s' ↦ bar_a j (z + n • q j) s' - u_j (z + n • q j) s')
                  fun _ _ _ _ h ↦ sub_right_inj.mp h]
                refine Finset.sum_subset_zero_on_sdiff (fun s' hs' ↦ Finset.mem_image.mpr
                  ⟨t - s', (Finset.mem_filter.mp hs').2.1, sub_sub_cancel t s'⟩)
                  (fun s' hs' ↦ ?_) (fun s' hs' ↦ ?_)
                · rcases Finset.mem_sdiff.mp hs' with ⟨hs'_im, hs'_nf⟩
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs'_im
                  have hts' : t - (t - f) ∈ F₀ := by rwa [sub_sub_cancel]
                  by_cases hs'M : t - f ∈ M_j
                  · simp [u_j, hs'M]
                  · simp only [u_j, hs'M, ↓reduceIte, sub_zero]
                    by_cases hs'S : t - f ∈ S j
                    · exact (hs'_nf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts', hs'S,
                        fun hM ↦ hs'M (Finset.mem_inter.mpr ⟨hM, hs'S⟩)⟩)).elim
                    · exact hkey1 j t ht_hit (t - f) hts' hs'S (z + n • q j) hn_Γ₃
                · rcases (Finset.mem_filter.mp hs').2 with ⟨_, hs'S, hs'M⟩
                  have hnotMj : s' ∉ M_j := fun h ↦ hs'M (Finset.mem_inter.mp h).1
                  simp only [u_j, hnotMj, ↓reduceIte, sub_zero]
                  have huniq : ∀ k : Fin m, k ≠ j → s' ∉ S k := fun k hkj hs'k ↦
                    hs'M (Finset.mem_filter.mpr ⟨Finset.mem_univ s', j, k, hkj.symm, hs'S, hs'k⟩)
                  exact (hbar_a_eq_a_of_unique j s' hs'S huniq (z + n • q j) hn_Γ₃).symm
              dsimp only [bar_h]
              linarith [Finset.sum_sub_distrib (s := F₀)
                (f := fun f ↦ bar_a j (z + n • q j) (t - f))
                (g := fun f ↦ u_j (z + n • q j) (t - f))]
            by_cases hex_a1 : ∃ s' ∈ Extra_j t, a (z + n • q j) s' = 1
            · obtain ⟨s', hs'_fl, ha1⟩ := hex_a1
              have h1 := Finset.single_le_sum (f := fun s'' ↦ (a (z + n • q j) s'' : ℝ))
                (fun s'' _ ↦ (ha_bd _ s'').1) hs'_fl
              rw [ha1, Int.cast_one] at h1
              have h2 := Finset.single_le_sum
                (f := fun t' ↦ ∑ s'' ∈ Extra_j t', (a (z + n • q j) s'' : ℝ))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (ha_bd _ _).1) htH
              dsimp only [err_j]; linarith
            · push Not at hex_a1
              have hsum_a0 : ∑ s' ∈ Extra_j t, (a (z + n • q j) s' : ℝ) = 0 :=
                Finset.sum_eq_zero fun s' hs' ↦ by
                  rw [(ha01 (z + n • q j) s').resolve_right (hex_a1 s' hs'), Int.cast_zero]
              rw [hsum_a0, add_zero] at hdecomp
              by_cases htT : t ∈ T j
              · have hbh_eq : bar_h j (z + n • q j) t = (h (z + n • q j) t : ℝ) :=
                  tendsto_nhds_unique (hlim_h j (z + n • q j) hn_Γ₃ t) <|
                    tendsto_const_nhds.congr fun r ↦ by
                      rw [← symAvg_const (N r) (h (z + n • q j) t : ℝ)]; congr 1; ext k
                      rw [hh_per_in j t htT _ (hmem_Γ₁ _ hn_Γ₃) (k • v j)
                        ((L' j).zsmul_mem (hvL j) k)]
                have hh0 : h (z + n • q j) t = 0 := (hh01 _ t).resolve_right fun h1 ↦
                  ht_ne (by rw [← hdecomp, hbh_eq, h1, Int.cast_one, hrhs1])
                have h1 := Finset.single_le_sum (f := fun t' ↦ 1 - (h (z + n • q j) t' : ℝ))
                  (fun t' _ ↦ sub_nonneg.mpr (hh_bd (z + n • q j) t').2)
                  (Finset.mem_filter.mpr ⟨htH, htT⟩)
                rw [hh0, Int.cast_zero, sub_zero] at h1; dsimp only [err_j]; linarith
              · exact (ht_ne (by rw [← hdecomp, hkey2 j t ht_hit htT _ hn_Γ₃, hrhs1])).elim
          · exfalso; apply ht_ne
            rw [show rhs_j t = 0 by simp [rhs_j, ht_hit]]
            exact Finset.sum_eq_zero fun f hf ↦ by
              have hnot : t - f ∉ M_j := fun hm ↦ ht_hit ⟨t - f, hm, by simpa using hf⟩
              simp [u_j, hnot]
      have hbad_lim : Tendsto (fun r ↦ symAvg (M_r r) bad_j) atTop (nhds 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ symAvg_nonneg fun _ ↦ by
          dsimp only [bad_j]; split_ifs <;> linarith)
          (Eventually.of_forall fun _ ↦ symAvg_mono hbad_le_err) herr_lim
      have hdeconv : ∀ n : ℤ, bad_j n = 0 →
          bar_a j (z + n • q j) s₀ = ∑ t : ZMod p, (g_inv (s₀ - t) : ℝ) * rhs_j t := fun n h0 ↦ by
        have hgood : ∀ t : ZMod p, (∑ f ∈ F₀, u_j (z + n • q j) (t - f)) = rhs_j t := by
          by_contra hng; simp only [bad_j, hng, ↓reduceIte] at h0; norm_num at h0
        have hu_eq : u_j (z + n • q j) s₀ = bar_a j (z + n • q j) s₀ := by
          simp only [u_j, M_j, hs₀_mem, ↓reduceIte]
        rw [← hu_eq]; exact deconv_zmod_prime (R := ℝ) hg_inv hgood s₀
      obtain ⟨n₀, hn₀_lt⟩ := exists_lt_one_of_tendsto_symAvg_zero hbad_lim
      have hn₀ : bad_j n₀ = 0 := by
        dsimp only [bad_j] at hn₀_lt ⊢; split_ifs at hn₀_lt ⊢ <;> [rfl; linarith]
      refine ⟨b j (z + n₀ • q j) s₀, squeeze_zero' (Eventually.of_forall fun _ ↦ symAvg_nonneg
        fun _ ↦ by split_ifs <;> linarith) (Eventually.of_forall fun _ ↦ symAvg_mono fun n ↦ ?_)
        hbad_lim⟩
      dsimp only [bad_j]; split_ifs with hb_eq hgood hgood <;> try linarith
      exfalso; apply hb_eq
      have h1 := hdeconv n (by
        dsimp only [bad_j]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hgood).elim)
      have h2 := hdeconv n₀ hn₀
      rw [hbar_a_eq j _ (hq_coset j n) s₀] at h1; rw [hbar_a_eq j _ (hq_coset j n₀) s₀] at h2
      exact Int.cast_injective (α := ℝ) (by linarith)
  -- Step 4: Sign Locking & Contradiction on `z + Γ₄`
  have hat_most_one : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      (∀ x y, x - z ∈ Γ₄ → y - z ∈ Γ₄ → b j₁ x s_target = b j₁ y s_target) ∨
      (∀ x y, x - z ∈ Γ₄ → y - z ∈ Γ₄ → b j₂ x s_target = b j₂ y s_target) := by
    by_contra hcontr; push Not at hcontr
    obtain ⟨j₁, j₂, hj12, ⟨u₁, v₁, hu₁, hv₁, hne₁⟩, ⟨u₂, v₂, hu₂, hv₂, hne₂⟩⟩ := hcontr
    have hs_S1 : s_target ∈ S j₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦
      hne₁ (hall u₁ v₁ (hΓ₄_le_Γ₃ hu₁) (hΓ₄_le_Γ₃ hv₁))⟩
    have hs_S2 : s_target ∈ S j₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦
      hne₂ (hall u₂ v₂ (hΓ₄_le_Γ₃ hu₂) (hΓ₄_le_Γ₃ hv₂))⟩
    have hs_M : s_target ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₁, j₂, hj12, hs_S1, hs_S2⟩
    let c_k : Fin m → ℤ := fun k ↦ if hk : s_target ∈ S k then
      (hM_const_density k s_target (Finset.mem_inter.mpr ⟨hs_M, hk⟩)).choose else b k z s_target
    have hc_lim : ∀ k : Fin m, Tendsto (fun r ↦ symAvg (M_r r)
        (fun n ↦ if b k (z + n • q k) s_target = c_k k then (0 : ℝ) else 1)) atTop (nhds 0) :=
      fun k ↦ by
        by_cases hk : s_target ∈ S k
        · simp only [c_k, hk, ↓reduceDIte]
          exact (hM_const_density k s_target (Finset.mem_inter.mpr ⟨hs_M, hk⟩)).choose_spec
        · simp only [c_k, hk, ↓reduceDIte]
          exact tendsto_const_nhds.congr fun r ↦ by
            trans symAvg (M_r r) (fun _ ↦ 0)
            · exact (symAvg_const (M_r r) 0).symm
            · congr 1; ext n
              have hEq := hnotS_const_b k s_target hk (z + n • q k) z (hq_coset k n) (by simp)
              simp only [hEq, ↓reduceIte]
    have hstep_eps : ∀ k : Fin m, s_target ∈ S k →
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          (∀ x, x - z ∈ Γ₃ → b k x s_target = c_k k ∨ b k x s_target = c_k k + ε) ∧
          (∃ x_star, x_star - z ∈ Γ₃ ∧ b k x_star s_target = c_k k + ε) := fun k hk ↦ by
      obtain ⟨h01_k, ⟨x₀, hx₀, h0⟩, ⟨x₁, hx₁, h1⟩⟩ := hS_spec k s_target hk
      have hdiff1 : b k x₁ s_target = b k x₀ s_target + 1 := by
        rw [hbar_a_eq k x₀ hx₀ s_target] at h0; rw [hbar_a_eq k x₁ hx₁ s_target] at h1
        exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      have hall_two : ∀ x, x - z ∈ Γ₃ →
          b k x s_target = b k x₀ s_target ∨ b k x s_target = b k x₀ s_target + 1 := fun x hx ↦ by
        rcases h01_k x hx with hx0 | hx1
        · left; rw [hbar_a_eq k x hx s_target] at hx0; rw [hbar_a_eq k x₀ hx₀ s_target] at h0
          exact Int.cast_injective (α := ℝ) (by linarith)
        · right; rw [hbar_a_eq k x hx s_target] at hx1; rw [hbar_a_eq k x₀ hx₀ s_target] at h0
          exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      obtain ⟨nc, hnc_lt⟩ := exists_lt_one_of_tendsto_symAvg_zero (hc_lim k)
      have hnc : b k (z + nc • q k) s_target = c_k k := by
        by_contra hne; simp only [hne, ↓reduceIte] at hnc_lt; linarith
      rcases hall_two (z + nc • q k) (hq_coset k nc) with hc0 | hc1
      · refine ⟨1, Or.inl rfl, fun x hx ↦ ?_, ⟨x₁, hx₁, by omega⟩⟩
        rcases hall_two x hx with h | h <;> [left; right] <;> omega
      · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_, ⟨x₀, hx₀, by omega⟩⟩
        rcases hall_two x hx with h | h <;> [right; left] <;> omega
    have hline_hit : ∀ (idxSet : Finset (Fin m)) (x_base w : Fin 2 → ℤ),
        x_base - z ∈ Γ₃ → w ∈ Γ₃ → (∀ k ∈ idxSet, w ∉ L' k) →
        ∃ n : ℤ, ∀ k ∈ idxSet, b k (x_base + n • w) s_target = c_k k :=
      fun idxSet x_base w hx_base hw_mem hw_avoid ↦ by
        let e_k : Fin m → ℤ := fun k ↦ coord k ⟨w, hw_mem⟩
        let sh_k : Fin m → ℤ := fun k ↦ coord k ⟨x_base - z, hx_base⟩
        let E : ℕ := (idxSet.sup fun k ↦ (e_k k).natAbs) + 1
        let Smax : ℕ := idxSet.sup fun k ↦ (sh_k k).natAbs
        have hE_pos : 1 ≤ E := by omega
        let L_r : ℕ → ℕ := fun r ↦ (M_r r - Smax) / E
        have hk_zero : ∀ k ∈ idxSet, Tendsto (fun r ↦ symAvg (L_r r) (fun n ↦
            if b k (x_base + n • w) s_target = c_k k then (0 : ℝ) else 1)) atTop (nhds 0) :=
          fun k hk ↦ by
            have hek_ne : e_k k ≠ 0 := fun h0 ↦ hw_avoid k hk ((hcoord_ker k ⟨w, hw_mem⟩).mp h0)
            have hpt : ∀ n : ℤ, b k (x_base + n • w) s_target =
                b k (z + (sh_k k + n * e_k k) • q k) s_target := fun n ↦ by
              let m_n : ℤ := sh_k k + n * e_k k
              have hdiff : (x_base + n • w) - (z + m_n • q k) ∈ L' k := by
                rw [show (x_base + n • w) - (z + m_n • q k) =
                    ((x_base - z) - sh_k k • q k) + n • (w - e_k k • q k) by
                  dsimp only [m_n]; rw [add_smul, mul_smul, smul_sub]; abel]
                exact (L' k).add_mem (hcoord_sub k ⟨x_base - z, hx_base⟩).1
                  ((L' k).zsmul_mem (hcoord_sub k ⟨w, hw_mem⟩).1 n)
              have hEq := hb_per k s_target (z + m_n • q k) (hmem_Γ₁ _ (hq_coset k m_n)) _ hdiff
              rwa [add_sub_cancel] at hEq
            simp_rw [hpt]
            have hfit : ∀ᶠ r in atTop, ∀ n : ℤ, -(L_r r : ℤ) ≤ n → n ≤ (L_r r : ℤ) →
                -(M_r r : ℤ) ≤ sh_k k + n * e_k k ∧ sh_k k + n * e_k k ≤ (M_r r : ℤ) := by
              filter_upwards [hM_r_top.eventually_ge_atTop Smax] with r hMr n hn1 hn2
              have he_le : (e_k k).natAbs ≤ E :=
                (Finset.le_sup (f := fun k' ↦ (e_k k').natAbs) hk).trans (Nat.le_succ _)
              have hsh_le : (sh_k k).natAbs ≤ Smax :=
                Finset.le_sup (f := fun k' ↦ (sh_k k').natAbs) hk
              have hprod : (n * e_k k).natAbs ≤ M_r r - Smax := by
                rw [Int.natAbs_mul]
                exact (Nat.mul_le_mul (by omega : n.natAbs ≤ L_r r) he_le).trans
                  (Nat.div_mul_le_self (M_r r - Smax) E)
              have habs : (sh_k k + n * e_k k).natAbs ≤ M_r r := by
                have := Int.natAbs_add_le (sh_k k) (n * e_k k); omega
              omega
            have hratio : ∃ C : ℝ, ∀ᶠ r in atTop,
                ((2 * M_r r + 1 : ℕ) : ℝ) ≤ C * ((2 * L_r r + 1 : ℕ) : ℝ) := by
              refine ⟨((4 * E : ℕ) : ℝ), ?_⟩
              filter_upwards [hM_r_top.eventually_ge_atTop (2 * Smax + 2 * E)] with r hMr
              have hLr_pos : 1 ≤ L_r r := (Nat.le_div_iff_mul_le hE_pos).mpr (by omega)
              have h1 : M_r r - Smax < (L_r r + 1) * E := by
                have := Nat.div_add_mod (M_r r - Smax) E; have := Nat.mod_lt (M_r r - Smax) hE_pos
                dsimp only [L_r]; nlinarith
              have h2 : M_r r ≤ 2 * (M_r r - Smax) := by omega
              exact_mod_cast (show 2 * M_r r + 1 ≤ (4 * E) * (2 * L_r r + 1) by nlinarith)
            exact tendsto_symAvg_affine_zero (fun _ ↦ by split_ifs <;> linarith) (hc_lim k)
              (sh_k k) (e_k k) hek_ne hfit hratio
        have htot : Tendsto (fun r ↦ symAvg (L_r r) (fun n ↦
            ∑ k ∈ idxSet, if b k (x_base + n • w) s_target = c_k k then (0 : ℝ) else 1))
            atTop (nhds 0) := by
          have hsum := tendsto_finsetSum idxSet hk_zero
          simp only [Finset.sum_const_zero] at hsum
          exact hsum.congr fun r ↦ (symAvg_sum idxSet (L_r r) _).symm
        obtain ⟨n, hn_lt⟩ := exists_lt_one_of_tendsto_symAvg_zero htot
        refine ⟨n, fun k hk ↦ by_contra fun hne ↦ ?_⟩
        have hsingle := Finset.single_le_sum
          (f := fun k' ↦ if b k' (x_base + n • w) s_target = c_k k' then (0 : ℝ) else 1)
          (fun _ _ ↦ by split_ifs <;> linarith) hk
        simp only [hne, ↓reduceIte] at hsingle; linarith
    let U : Fin m → AffineSubspace ℝ (Fin 2 → ℝ) := fun k ↦ (realSpan (L' k)).toAffineSubspace
    have hU_ne : ∀ k : Fin m, U k ≠ ⊤ := fun k htop ↦
      realSpan_ne_top_of_rank_one (hL'_rank k) <| eq_top_iff.mpr fun x _ ↦
        show x ∈ U k from htop.symm ▸ AffineSubspace.mem_top ℝ (Fin 2 → ℝ) x
    obtain ⟨v₀, hv₀_mem, hv₀_avoid⟩ := exists_mem_finiteIndex_notMem_affineSubspaces hΓ₃_fin U hU_ne
    obtain ⟨n₀, hn₀⟩ := hline_hit Finset.univ z v₀ (by simp) hv₀_mem fun k _ hmem ↦
      hv₀_avoid k (mem_realSpan_of_mem hmem)
    let x₀ : Fin 2 → ℤ := z + n₀ • v₀
    have hx₀_Γ₃ : x₀ - z ∈ Γ₃ := by rw [add_sub_cancel_left]; exact Γ₃.zsmul_mem hv₀_mem n₀
    let C₀ : ℤ := a x₀ s_target
    have hC₀_01 : C₀ = 0 ∨ C₀ = 1 := ha01 x₀ s_target
    have hC₀_sum : C₀ = a w' s_target + ∑ k : Fin m, c_k k := by
      dsimp only [C₀]; rw [ha_sum x₀ (hmem_Γ₁ x₀ hx₀_Γ₃) s_target]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ hn₀ k (Finset.mem_univ k)
    have hlock : ∀ j : Fin m, s_target ∈ S j →
        ∀ x, x - z ∈ Γ₃ → b j x s_target = c_k j ∨ b j x s_target = c_k j + (1 - 2 * C₀) :=
      fun j hj ↦ by
        obtain ⟨ε, hε, hvals, ⟨x_star, hx_star, hstar⟩⟩ := hstep_eps j hj
        let v'_j : Fin 2 → ℤ := (D₀ : ℤ) • v j
        have hv'_Lj : v'_j ∈ L' j := (L' j).zsmul_mem (hvL j) (D₀ : ℤ)
        have hv'_ne0 : v'_j ≠ 0 := fun h0 ↦ hv0 j <| funext fun i ↦ by
          have hi := congrFun h0 i; simp [v'_j] at hi; exact hi.resolve_left (by omega)
        obtain ⟨n₁, hn₁⟩ := hline_hit (Finset.univ.erase j) x_star v'_j hx_star (hD₀_mem (v j))
          fun k hk hmem ↦ hL'_span (Finset.ne_of_mem_erase hk).symm <| by
            rw [realSpan_eq_span_singleton (hL'_rank j) hv'_Lj hv'_ne0,
              realSpan_eq_span_singleton (hL'_rank k) hmem hv'_ne0]
        let x₁ : Fin 2 → ℤ := x_star + n₁ • v'_j
        have hx₁_Γ₃ : x₁ - z ∈ Γ₃ := by
          rw [show x₁ - z = (x_star - z) + n₁ • v'_j by dsimp only [x₁]; abel]
          exact Γ₃.add_mem hx_star (Γ₃.zsmul_mem (hD₀_mem (v j)) n₁)
        have hb_j_x₁ : b j x₁ s_target = c_k j + ε := by
          rw [show x₁ = x_star + n₁ • v'_j from rfl,
            hb_per j s_target x_star (hmem_Γ₁ x_star hx_star) _ ((L' j).zsmul_mem hv'_Lj n₁)]
          exact hstar
        have ha_x₁ : a x₁ s_target = C₀ + ε := by
          rw [ha_sum x₁ (hmem_Γ₁ x₁ hx₁_Γ₃) s_target, hC₀_sum,
            ← Finset.add_sum_erase Finset.univ (fun k ↦ b k x₁ s_target) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ c_k (Finset.mem_univ j), hb_j_x₁,
            Finset.sum_congr rfl fun k hk ↦ hn₁ k hk]; ring
        have hε_eq : ε = 1 - 2 * C₀ := by
          rcases hC₀_01 with h0 | h1 <;> rcases hε with rfl | rfl <;>
            rcases ha01 x₁ s_target with ha0 | ha1 <;> omega
        exact hε_eq ▸ hvals
    have hex_dev : ∀ j : Fin m, s_target ∈ S j →
        (∃ u v, u - z ∈ Γ₄ ∧ v - z ∈ Γ₄ ∧ b j u s_target ≠ b j v s_target) →
        ∃ x, x - z ∈ Γ₄ ∧ b j x s_target = c_k j + (1 - 2 * C₀) := fun j hj ⟨u, v, hu, hv, huv⟩ ↦ by
      rcases hlock j hj u (hΓ₄_le_Γ₃ hu) with hu1 | hu2
      · rcases hlock j hj v (hΓ₄_le_Γ₃ hv) with hv1 | hv2
        · exact (huv (hu1.trans hv1.symm)).elim
        · exact ⟨v, hv, hv2⟩
      · exact ⟨u, hu, hu2⟩
    obtain ⟨x₁, hx₁_Γ₄, hbx₁⟩ := hex_dev j₁ hs_S1 ⟨u₁, v₁, hu₁, hv₁, hne₁⟩
    obtain ⟨x₂, hx₂_Γ₄, hbx₂⟩ := hex_dev j₂ hs_S2 ⟨u₂, v₂, hu₂, hv₂, hne₂⟩
    have hx21 : x₂ - x₁ ∈ Γ₄ := by
      rw [show x₂ - x₁ = (x₂ - z) - (x₁ - z) by abel]; exact Γ₄.sub_mem hx₂_Γ₄ hx₁_Γ₄
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ_eq⟩ := AddSubgroup.mem_sup.mp (hΓ₄_le_pair j₁ j₂ hj12 hx21)
    let y : Fin 2 → ℤ := x₁ + ℓ₁
    have hy_Γ₃ : y - z ∈ Γ₃ := by
      rw [show y - z = (x₁ - z) + ℓ₁ by dsimp only [y]; abel]
      exact Γ₃.add_mem (hΓ₄_le_Γ₃ hx₁_Γ₄) hℓ₁.2
    have hby₁ : b j₁ y s_target = c_k j₁ + (1 - 2 * C₀) := by
      dsimp only [y]
      rw [hb_per j₁ s_target x₁ (hmem_Γ₁ x₁ (hΓ₄_le_Γ₃ hx₁_Γ₄)) ℓ₁ hℓ₁.1]; exact hbx₁
    have hby₂ : b j₂ y s_target = c_k j₂ + (1 - 2 * C₀) := by
      rw [show y = x₂ + (-ℓ₂) by
          dsimp only [y]; rw [show ℓ₁ = (x₂ - x₁) - ℓ₂ by rw [← hℓ_eq]; abel]; abel,
        hb_per j₂ s_target x₂ (hmem_Γ₁ x₂ (hΓ₄_le_Γ₃ hx₂_Γ₄)) (-ℓ₂) ((L' j₂).neg_mem hℓ₂.1)]
      exact hbx₂
    have ha_y : a y s_target = C₀ + ∑ k : Fin m, (b k y s_target - c_k k) := by
      rw [ha_sum y (hmem_Γ₁ y hy_Γ₃) s_target, hC₀_sum, Finset.sum_sub_distrib]; ring
    have hall_diff : ∀ k : Fin m, b k y s_target - c_k k = 0 ∨
        b k y s_target - c_k k = 1 - 2 * C₀ := fun k ↦ by
      by_cases hk : s_target ∈ S k
      · rcases hlock k hk y hy_Γ₃ with h | h <;> [left; right] <;> omega
      · left; simp only [c_k, hk, ↓reduceDIte]
        exact sub_eq_zero.mpr (hnotS_const_b k s_target hk y z hy_Γ₃ (by simp))
    rcases hC₀_01 with hC0 | hC1
    · have hpair := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ b k y s_target - c_k k)
        (Finset.subset_univ ({j₁, j₂} : Finset (Fin m))) fun k _ _ ↦ by
          rcases hall_diff k with h | h <;> omega
      rw [Finset.sum_pair hj12, hby₁, hby₂] at hpair
      rcases ha01 y s_target with ha0 | ha1 <;> omega
    · have hpair : ∑ k : Fin m, (b k y s_target - c_k k) ≤
          ∑ k ∈ ({j₁, j₂} : Finset (Fin m)), (b k y s_target - c_k k) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ -(b k y s_target - c_k k))
          (Finset.subset_univ ({j₁, j₂} : Finset (Fin m))) fun k _ _ ↦ by
            rcases hall_diff k with h | h <;> omega
        simp only [Finset.sum_neg_distrib] at this; linarith
      rw [Finset.sum_pair hj12, hby₁, hby₂] at hpair
      rcases ha01 y s_target with ha0 | ha1 <;> omega
  -- Finish: at most one `b j (·, s_target)` is non-constant on `z + Γ₄`
  by_cases hex_nc : ∃ j₀ : Fin m, ¬ ∀ x y, x - z ∈ Γ₄ → y - z ∈ Γ₄ →
      b j₀ x s_target = b j₀ y s_target
  · obtain ⟨j₀, hj₀_nc⟩ := hex_nc
    have hother : ∀ k : Fin m, k ≠ j₀ → ∀ x y, x - z ∈ Γ₄ → y - z ∈ Γ₄ →
        b k x s_target = b k y s_target := fun k hkj ↦
      (hat_most_one j₀ k hkj.symm).resolve_left hj₀_nc
    refine isKPeriodicOnCoset_iff.mpr ⟨L' j₀ ⊓ Γ₄, inf_le_right,
      by rw [rank_inf_finiteIndex (L' j₀) hΓ₄_fin, hL'_rank j₀]; norm_cast, fun x hx l hl ↦ ?_⟩
    have hxl : x + l - z ∈ Γ₄ := by
      rw [show x + l - z = (x - z) + l by abel]; exact Γ₄.add_mem hx hl.2
    change a (x + l) s_target = a x s_target
    rw [ha_sum (x + l) (hmem_Γ₁ _ (hΓ₄_le_Γ₃ hxl)) s_target,
      ha_sum x (hmem_Γ₁ _ (hΓ₄_le_Γ₃ hx)) s_target]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j₀
    · subst hkj; exact hb_per k s_target x (hmem_Γ₁ _ (hΓ₄_le_Γ₃ hx)) l hl.1
    · exact hother k hkj (x + l) x hxl hx
  · push Not at hex_nc
    refine isKPeriodicOnCoset_iff.mpr ⟨Γ₄, le_rfl,
      (show ((1 : ℕ) : Cardinal) ≤ (2 : Cardinal) by norm_cast).trans
        ((finiteIndex_iff_le_rank Γ₄).mp hΓ₄_fin), fun x hx l hl ↦ ?_⟩
    have hxl : x + l - z ∈ Γ₄ := by
      rw [show x + l - z = (x - z) + l by abel]; exact Γ₄.add_mem hx hl
    change a (x + l) s_target = a x s_target
    rw [ha_sum (x + l) (hmem_Γ₁ _ (hΓ₄_le_Γ₃ hxl)) s_target,
      ha_sum x (hmem_Γ₁ _ (hΓ₄_le_Γ₃ hx)) s_target]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hex_nc k (x + l) x hxl hx

end CoreLifting

end Papers.arxiv_2301_11255
