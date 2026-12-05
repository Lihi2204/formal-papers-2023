module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.SymplecticCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Stabilizer Group Intersections (`arXiv:2308.07014`, Section 3, Lemma 7)

This module proves the exact disjointness probability for random rank-`n` stabilizer groups via
double counting, **Lemma 7** (`\label{lemma:dn}`, `main.tex:430-480`), and the strict
subspace-progress lower bound used in **Theorem 8**.

## Main definitions

* `Papers.arxiv_2308_07014.uniformMaxStabilizer`: uniform probability distribution over all
  rank-`n` stabilizer groups.

## Main results

* `Papers.arxiv_2308_07014.disjoint_lagrangian_ratio`, `prob_stabilizerInter_eq_one`:
  exact disjointness probability $\prod_{j=0}^{r-1} \frac{2^{n-j}}{2^{n-j} + 1}$.
* `Papers.arxiv_2308_07014.lemma_dn`: **Lemma 7** (`lemma:dn`, `main.tex:430-480`),
  $\Pr_{\mathcal{T}}[\mathcal{S} \cap \mathcal{T} \neq \{I\}] \ge \frac{1}{2^{n-r+1} + 1}$
  for any rank-`r` stabilizer group (`0 < r`).
* `Papers.arxiv_2308_07014.prob_stabilizerInter_not_subset_ge`: progress lower bound
  $\Pr_{\mathcal{T}}[\mathcal{S} \cap \mathcal{T} \not\subseteq U] \ge
  \frac{1}{2(2^{n-r+1} + 1)}$ for any proper subspace $U \subsetneq \mathrm{symp}(\mathcal{S})$.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga hih hps (hfa.trans hfga)

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod s f (fun _ ↦ 1) hf0 hf1

/-! ### 1. Double counting disjoint Lagrangians -/

private lemma natCard_disjointLagrangians_eq_std {n r : ℕ} (hr : r ≤ n) (W : IsoSubspace n r) :
    Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} =
      Nat.card {L : Lagrangian n // (stdIsoSubspace n r hr).1 ⊓ L.1 = ⊥} := by
  obtain ⟨C, hCW⟩ := exists_clifford_map_eq_stdIsoSubspace hr W
  let mapL : Lagrangian n → Lagrangian n := fun L ↦
    ⟨Submodule.map C.sympEquiv.toLinearMap L.1,
      fun u hu v hv ↦ by
        rcases Submodule.mem_map.mp hu with ⟨u', hu', rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨v', hv', rfl⟩
        simpa [C.sympEquiv_preserves_inner] using L.2.1 u' hu' v' hv',
      by rw [LinearEquiv.finrank_map_eq, L.2.2]⟩
  let invL : Lagrangian n → Lagrangian n := fun L ↦
    ⟨Submodule.map C.sympEquiv.symm.toLinearMap L.1,
      fun u hu v hv ↦ by
        rcases Submodule.mem_map.mp hu with ⟨u', hu', rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨v', hv', rfl⟩
        have h1 : C.sympEquiv (C.sympEquiv.symm u') = u' := C.sympEquiv.apply_symm_apply u'
        have h2 : C.sympEquiv (C.sympEquiv.symm v') = v' := C.sympEquiv.apply_symm_apply v'
        have hpres := C.sympEquiv_preserves_inner (C.sympEquiv.symm u') (C.sympEquiv.symm v')
        rw [h1, h2] at hpres
        simpa [← hpres] using L.2.1 u' hu' v' hv',
      by rw [LinearEquiv.finrank_map_eq, L.2.2]⟩
  have hmap_inf : ∀ (A B : Submodule (ZMod 2) (SymplecticSpace n)),
      Submodule.map C.sympEquiv.toLinearMap (A ⊓ B) =
        Submodule.map C.sympEquiv.toLinearMap A ⊓ Submodule.map C.sympEquiv.toLinearMap B := by
    intro A B
    apply le_antisymm
    · exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    · rintro y ⟨hyA, hyB⟩
      rcases Submodule.mem_map.mp hyA with ⟨x₁, hx₁, rfl⟩
      rcases Submodule.mem_map.mp hyB with ⟨x₂, hx₂, heq⟩
      have h12 : x₁ = x₂ := C.sympEquiv.injective heq.symm
      exact Submodule.mem_map.mpr ⟨x₁, ⟨hx₁, h12 ▸ hx₂⟩, rfl⟩
  let e : {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} ≃
      {L : Lagrangian n // (stdIsoSubspace n r hr).1 ⊓ L.1 = ⊥} :=
    { toFun := fun ⟨L, hdisj⟩ ↦
        ⟨mapL L, by rw [← hCW, ← hmap_inf, hdisj, Submodule.map_bot]⟩
      invFun := fun ⟨L, hdisj⟩ ↦
        ⟨invL L, by
          apply le_antisymm _ bot_le
          intro x hx
          have hx' : C.sympEquiv x ∈ (stdIsoSubspace n r hr).1 ⊓ L.1 := by
            refine ⟨?_, ?_⟩
            · rw [← hCW]; exact Submodule.mem_map.mpr ⟨x, hx.1, rfl⟩
            · rcases Submodule.mem_map.mp hx.2 with ⟨y, hy, hyx⟩
              have : C.sympEquiv x = y := by
                rw [← hyx]; exact C.sympEquiv.apply_symm_apply y
              rwa [this]
          rw [hdisj, Submodule.mem_bot] at hx'
          exact C.sympEquiv.injective (hx'.trans (map_zero C.sympEquiv).symm)⟩
      left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only [mapL, invL]
        rw [← Submodule.map_comp]
        ext x; simp))
      right_inv := fun ⟨L, _⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only [mapL, invL]
        rw [← Submodule.map_comp]
        ext x; simp)) }
  exact Nat.card_congr e

private abbrev OrderedBasis (r : ℕ) :=
  {b : Fin r → (Fin r → ZMod 2) // LinearIndependent (ZMod 2) b}

private lemma natCard_orderedBasis_pos (r : ℕ) : 0 < Nat.card (OrderedBasis r) := by
  have hind : LinearIndependent (ZMod 2) (fun i : Fin r ↦ Pi.single i (1 : ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have _ : Nonempty (OrderedBasis r) := ⟨⟨fun i ↦ Pi.single i (1 : ZMod 2), hind⟩⟩
  exact Nat.card_pos

private lemma natCard_isoTuple_eq_mul (n r : ℕ) :
    Nat.card (IsoTuple n r) = Nat.card (IsoSubspace n r) * Nat.card (OrderedBasis r) := by
  classical
  let _ : Fintype (IsoSubspace n r) := Fintype.ofFinite _
  let proj : IsoTuple n r → IsoSubspace n r := fun v ↦
    ⟨Submodule.span (ZMod 2) (Set.range v.1),
      isIsotropic_span_range v.2.2,
      by rw [finrank_span_eq_card v.2.1, Fintype.card_fin]⟩
  let e : IsoTuple n r ≃ Σ W : IsoSubspace n r, {v : IsoTuple n r // proj v = W} :=
    (Equiv.sigmaFiberEquiv proj).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ W : IsoSubspace n r,
      Fintype.card {v : IsoTuple n r // proj v = W} = Nat.card (OrderedBasis r) := by
    intro W
    let φ : W.1 ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
      ((Module.finBasis (ZMod 2) W.1).reindex (finCongr W.2.2)).equivFun
    let efib : {v : IsoTuple n r // proj v = W} ≃ OrderedBasis r :=
      { toFun := fun ⟨v, hv⟩ ↦
          let f : Fin r → W.1 := fun i ↦
            ⟨v.1 i, by rw [← hv]; exact Submodule.subset_span ⟨i, rfl⟩⟩
          ⟨fun i ↦ φ (f i), by
            have hf_ind : LinearIndependent (ZMod 2) f := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              exact Fintype.linearIndependent_iff.mp v.2.1 c
                (by simpa [f] using congrArg Subtype.val hc)
            exact hf_ind.map' φ.toLinearMap (LinearEquiv.ker φ)⟩
        invFun := fun ⟨b, hb⟩ ↦
          let v : Fin r → SymplecticSpace n := fun i ↦ (φ.symm (b i)).1
          have hv_ind : LinearIndependent (ZMod 2) v := by
            have h1 := hb.map' φ.symm.toLinearMap (LinearEquiv.ker φ.symm)
            exact h1.map' W.1.subtype (Submodule.ker_subtype _)
          have hv_iso : ∀ i j, PauliOp.symplecticInner (v i) (v j) = 0 :=
            fun i j ↦ W.2.1 (v i) (φ.symm (b i)).2 (v j) (φ.symm (b j)).2
          have hv_span : Submodule.span (ZMod 2) (Set.range v) = W.1 := by
            have hle : Submodule.span (ZMod 2) (Set.range v) ≤ W.1 := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (φ.symm (b i)).2
            have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) =
                Module.finrank (ZMod 2) W.1 := by
              rw [finrank_span_eq_card hv_ind, Fintype.card_fin, W.2.2]
            exact Submodule.eq_of_le_of_finrank_eq hle hdim
          ⟨⟨v, hv_ind, hv_iso⟩, Subtype.ext hv_span⟩
        left_inv := fun ⟨⟨v, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by simp))
        right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr efib]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

private lemma natCard_disjointIsoTuple_eq_mul (n r : ℕ) (L : Lagrangian n) :
    Nat.card (DisjointIsoTuple n r L) =
      Nat.card {W : IsoSubspace n r // W.1 ⊓ L.1 = ⊥} * Nat.card (OrderedBasis r) := by
  classical
  let _ : Fintype (IsoSubspace n r) := Fintype.ofFinite _
  let proj : DisjointIsoTuple n r L → {W : IsoSubspace n r // W.1 ⊓ L.1 = ⊥} := fun v ↦
    ⟨⟨Submodule.span (ZMod 2) (Set.range v.1.1),
      isIsotropic_span_range v.1.2.2,
      by rw [finrank_span_eq_card v.1.2.1, Fintype.card_fin]⟩, v.2⟩
  let e : DisjointIsoTuple n r L ≃
      Σ W : {W : IsoSubspace n r // W.1 ⊓ L.1 = ⊥}, {v : DisjointIsoTuple n r L // proj v = W} :=
    (Equiv.sigmaFiberEquiv proj).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ W : {W : IsoSubspace n r // W.1 ⊓ L.1 = ⊥},
      Fintype.card {v : DisjointIsoTuple n r L // proj v = W} = Nat.card (OrderedBasis r) := by
    intro ⟨W, hWdisj⟩
    let φ : W.1 ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
      ((Module.finBasis (ZMod 2) W.1).reindex (finCongr W.2.2)).equivFun
    let efib : {v : DisjointIsoTuple n r L // proj v = ⟨W, hWdisj⟩} ≃ OrderedBasis r :=
      { toFun := fun ⟨v, hv⟩ ↦
          have hspan : Submodule.span (ZMod 2) (Set.range v.1.1) = W.1 :=
            congrArg (fun x : {W : IsoSubspace n r // W.1 ⊓ L.1 = ⊥} ↦ x.1.1) hv
          let f : Fin r → W.1 := fun i ↦
            ⟨v.1.1 i, by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩⟩
          ⟨fun i ↦ φ (f i), by
            have hf_ind : LinearIndependent (ZMod 2) f := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              exact Fintype.linearIndependent_iff.mp v.1.2.1 c
                (by simpa [f] using congrArg Subtype.val hc)
            exact hf_ind.map' φ.toLinearMap (LinearEquiv.ker φ)⟩
        invFun := fun ⟨b, hb⟩ ↦
          let v : Fin r → SymplecticSpace n := fun i ↦ (φ.symm (b i)).1
          have hv_ind : LinearIndependent (ZMod 2) v := by
            have h1 := hb.map' φ.symm.toLinearMap (LinearEquiv.ker φ.symm)
            exact h1.map' W.1.subtype (Submodule.ker_subtype _)
          have hv_iso : ∀ i j, PauliOp.symplecticInner (v i) (v j) = 0 :=
            fun i j ↦ W.2.1 (v i) (φ.symm (b i)).2 (v j) (φ.symm (b j)).2
          have hv_span : Submodule.span (ZMod 2) (Set.range v) = W.1 := by
            have hle : Submodule.span (ZMod 2) (Set.range v) ≤ W.1 := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (φ.symm (b i)).2
            have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) =
                Module.finrank (ZMod 2) W.1 := by
              rw [finrank_span_eq_card hv_ind, Fintype.card_fin, W.2.2]
            exact Submodule.eq_of_le_of_finrank_eq hle hdim
          ⟨⟨⟨v, hv_ind, hv_iso⟩, hv_span.symm ▸ hWdisj⟩, Subtype.ext (Subtype.ext hv_span)⟩
        left_inv := fun ⟨⟨⟨v, _⟩, _⟩, _⟩ ↦
          Subtype.ext (Subtype.ext (Subtype.ext (funext fun i ↦ by simp)))
        right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr efib]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- Exact disjointness ratio over all Lagrangians for any `r`-dimensional isotropic subspace `W`. -/
theorem disjoint_lagrangian_ratio {n r : ℕ} (hr : r ≤ n) (W : IsoSubspace n r) :
    (Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} : ℝ) / (Nat.card (Lagrangian n) : ℝ) =
      ∏ j : Fin r, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1)) := by
  classical
  let _ : Fintype (IsoSubspace n r) := Fintype.ofFinite _
  let _ : Fintype (Lagrangian n) := Fintype.ofFinite _
  let L₀ : Lagrangian n := stdIsoSubspace n n le_rfl
  have hLag_pos : 0 < Nat.card (Lagrangian n) := @Nat.card_pos _ ⟨L₀⟩ _
  have hIso_pos : 0 < Nat.card (IsoSubspace n r) := @Nat.card_pos _ ⟨W⟩ _
  have hOB_pos : 0 < Nat.card (OrderedBasis r) := natCard_orderedBasis_pos r
  let Pairs := {p : IsoSubspace n r × Lagrangian n // p.1.1 ⊓ p.2.1 = ⊥}
  have hcount1 : Nat.card Pairs =
      Nat.card (IsoSubspace n r) * Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} := by
    let e1 : Pairs ≃ Σ W' : IsoSubspace n r, {L : Lagrangian n // W'.1 ⊓ L.1 = ⊥} :=
      { toFun := fun ⟨⟨W', L⟩, h⟩ ↦ ⟨W', ⟨L, h⟩⟩
        invFun := fun ⟨W', ⟨L, h⟩⟩ ↦ ⟨⟨W', L⟩, h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ W' : IsoSubspace n r,
        Fintype.card {L : Lagrangian n // W'.1 ⊓ L.1 = ⊥} =
          Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} := fun W' ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_disjointLagrangians_eq_std hr W',
        natCard_disjointLagrangians_eq_std hr W]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcount2 : Nat.card Pairs =
      Nat.card (Lagrangian n) * Nat.card {W' : IsoSubspace n r // W'.1 ⊓ L₀.1 = ⊥} := by
    let e2 : Pairs ≃ Σ L : Lagrangian n, {W' : IsoSubspace n r // W'.1 ⊓ L.1 = ⊥} :=
      { toFun := fun ⟨⟨W', L⟩, h⟩ ↦ ⟨L, ⟨W', h⟩⟩
        invFun := fun ⟨L, ⟨W', h⟩⟩ ↦ ⟨⟨W', L⟩, h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ L : Lagrangian n,
        Fintype.card {W' : IsoSubspace n r // W'.1 ⊓ L.1 = ⊥} =
          Nat.card {W' : IsoSubspace n r // W'.1 ⊓ L₀.1 = ⊥} := fun L ↦ by
      rw [← Nat.card_eq_fintype_card]
      have h1 := natCard_disjointIsoTuple_eq_mul n r L
      have h2 := natCard_disjointIsoTuple_eq_mul n r L₀
      rw [natCard_disjointIsoTuple n r L] at h1
      rw [natCard_disjointIsoTuple n r L₀] at h2
      exact Nat.eq_of_mul_eq_mul_right hOB_pos (h1.symm.trans h2)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcross :
      Nat.card (IsoSubspace n r) * Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} =
        Nat.card (Lagrangian n) * Nat.card {W' : IsoSubspace n r // W'.1 ⊓ L₀.1 = ⊥} :=
    hcount1.symm.trans hcount2
  have hratio_sub :
      (Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} : ℝ) / (Nat.card (Lagrangian n) : ℝ) =
        (Nat.card (DisjointIsoTuple n r L₀) : ℝ) / (Nat.card (IsoTuple n r) : ℝ) := by
    rw [natCard_disjointIsoTuple_eq_mul n r L₀, natCard_isoTuple_eq_mul n r]
    have hLag_ne : (Nat.card (Lagrangian n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLag_pos.ne'
    have hIso_ne : (Nat.card (IsoSubspace n r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIso_pos.ne'
    have hOB_ne : (Nat.card (OrderedBasis r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hOB_pos.ne'
    have hcrossR :
        (Nat.card (IsoSubspace n r) : ℝ) * (Nat.card {L : Lagrangian n // W.1 ⊓ L.1 = ⊥} : ℝ) =
          (Nat.card (Lagrangian n) : ℝ) *
            (Nat.card {W' : IsoSubspace n r // W'.1 ⊓ L₀.1 = ⊥} : ℝ) := by
      exact_mod_cast hcross
    push_cast
    rw [div_eq_div_iff hLag_ne (mul_ne_zero hIso_ne hOB_ne)]
    linear_combination hcrossR * (Nat.card (OrderedBasis r) : ℝ)
  rw [hratio_sub, natCard_disjointIsoTuple n r L₀, natCard_isoTuple n r]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < n := lt_of_lt_of_le j.2 hr
  have hle1 : 2 ^ n ≤ 2 ^ (2 * n - j.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle2 : 2 ^ j.1 ≤ 2 ^ (2 * n - j.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
  push_cast
  have hpow1 : (2 : ℝ) ^ (2 * n - j.1) =
      (2 : ℝ) ^ j.1 * (2 : ℝ) ^ (n - j.1) * (2 : ℝ) ^ (n - j.1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ j.1 * (2 : ℝ) ^ (n - j.1) := by
    rw [← pow_add]; congr 1; omega
  have hden1 : (2 : ℝ) ^ (2 * n - j.1) - (2 : ℝ) ^ j.1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ j.1 < (2 : ℝ) ^ (2 * n - j.1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : j.1 < 2 * n - j.1)
    linarith
  have hden2 : (2 : ℝ) ^ (n - j.1) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2, hpow1, hpow2]
  ring

/-! ### 2. Uniform rank-`n` stabilizer groups and Lemma 7 -/

theorem finite_maxStabilizer (n : ℕ) : Finite (MaxStabilizer n) := by
  have hinj : Function.Injective
      (fun T : MaxStabilizer n ↦ (T.1.stabilizer : Set (PauliOp (Fin n)))) := by
    intro T₁ T₂ h
    apply Subtype.ext
    cases T₁ with
    | mk S₁ h₁ =>
      cases T₂ with
      | mk S₂ h₂ =>
        cases S₁; cases S₂
        simp only [StabilizerCode.mk.injEq]
        exact SetLike.coe_injective h
  exact Finite.of_injective _ hinj

theorem nonempty_maxStabilizer (n : ℕ) : Nonempty (MaxStabilizer n) := by
  let g : Fin n → PauliOp (Fin n) := fun i ↦ singleZPauli i
  have hsq : ∀ i, g i * g i = 1 := fun i ↦ singleZPauli_mul_self i
  have hcomm : ∀ i j, Commute (g i) (g j) := fun i j ↦ by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [g, PauliOp.symplecticVec_apply]
  have hind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg Prod.snd (congrFun hc i)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Prod.snd_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [g, PauliOp.symplecticVec_apply] using hi
    · intro j _ hj
      simp [g, PauliOp.symplecticVec_apply, Pi.single_eq_of_ne hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨⟨stabilizerOfGenerators g hsq hcomm hind,
    stabilizerRank_stabilizerOfGenerators g hsq hcomm hind⟩⟩

/-- Uniform probability distribution over all rank-`n` (maximal) stabilizer groups
$\mathcal{T} \subset \mathcal{G}_n$ (`main.tex:430`). -/
noncomputable def uniformMaxStabilizer (n : ℕ) : PMF (MaxStabilizer n) :=
  let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
  let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
  let _ : Nonempty (MaxStabilizer n) := nonempty_maxStabilizer n
  Cslib.Probability.PMF.uniformOfFintype (MaxStabilizer n)

theorem uniformMaxStabilizer_apply (n : ℕ) (T : MaxStabilizer n) :
    uniformMaxStabilizer n T = (Nat.card (MaxStabilizer n) : ENNReal)⁻¹ := by
  let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
  let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
  let _ : Nonempty (MaxStabilizer n) := nonempty_maxStabilizer n
  dsimp only [uniformMaxStabilizer]
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card]

theorem uniformMaxStabilizer_toOuterMeasure_toReal (n : ℕ) (E : Set (MaxStabilizer n)) :
    ((uniformMaxStabilizer n).toOuterMeasure E).toReal =
      (Nat.card {T : MaxStabilizer n // T ∈ E} : ℝ) / (Nat.card (MaxStabilizer n) : ℝ) := by
  classical
  let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
  let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
  let _ : Nonempty (MaxStabilizer n) := nonempty_maxStabilizer n
  rw [PMF.toOuterMeasure_apply]
  have hsum :
      (∑' T : MaxStabilizer n, E.indicator (uniformMaxStabilizer n) T) =
        ((Finset.univ.filter fun T : MaxStabilizer n ↦ T ∈ E).card : ENNReal) *
          (Nat.card (MaxStabilizer n) : ENNReal)⁻¹ := by
    rw [tsum_fintype]
    simp_rw [Set.indicator_apply]
    rw [← Finset.sum_filter]
    have hconst : ∀ T ∈ Finset.univ.filter (fun T : MaxStabilizer n ↦ T ∈ E),
        uniformMaxStabilizer n T = (Nat.card (MaxStabilizer n) : ENNReal)⁻¹ := fun T _ ↦
      uniformMaxStabilizer_apply n T
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 1
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

private lemma natCard_fiber_maxStabilizer (n : ℕ) (L : Lagrangian n) :
    Nat.card {T : MaxStabilizer n // T.1.symplecticSubspace = L.1} = 2 ^ n := by
  let b : Module.Basis (Fin n) (ZMod 2) L.1 :=
    (Module.finBasis (ZMod 2) L.1).reindex (finCongr L.2.2)
  let g₀ : Fin n → PauliOp (Fin n) := fun i ↦ PauliOp.ofLocalFactors 0 (b i).1
  have hg₀_sq : ∀ i, g₀ i * g₀ i = 1 := fun i ↦ ofLocalFactors_zero_mul_self (b i).1
  have hg₀_comm : ∀ i j, Commute (g₀ i) (g₀ j) := fun i j ↦ by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    simpa [g₀, PauliOp.symplecticVec_ofLocalFactors] using L.2.1 (b i).1 (b i).2 (b j).1 (b j).2
  have hg₀_ind : LinearIndependent (ZMod 2) (fun i ↦ (g₀ i).symplecticVec) := by
    have hfn : (fun i ↦ (g₀ i).symplecticVec) = fun i ↦ (b i : SymplecticSpace n) :=
      funext fun i ↦ PauliOp.symplecticVec_ofLocalFactors 0 (b i).1
    rw [hfn]
    exact b.linearIndependent.map' L.1.subtype (Submodule.ker_subtype _)
  have hspan_g₀ : Submodule.span (ZMod 2) (Set.range fun i ↦ (g₀ i).symplecticVec) = L.1 := by
    have hfn : (fun i ↦ (g₀ i).symplecticVec) = fun i ↦ (b i : SymplecticSpace n) :=
      funext fun i ↦ PauliOp.symplecticVec_ofLocalFactors 0 (b i).1
    rw [hfn]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (b i).2
    · intro v hv
      have hrep : (∑ i : Fin n, b.repr ⟨v, hv⟩ i • (b i : SymplecticSpace n)) = v := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
      rw [← hrep]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let mkStab : (Fin n → ZMod 2) → {T : MaxStabilizer n // T.1.symplecticSubspace = L.1} :=
    fun s ↦
      let gs : Fin n → PauliOp (Fin n) := fun i ↦
        if s i = 0 then g₀ i else PauliOp.negOne * g₀ i
      have hgs_symp : ∀ i, (gs i).symplecticVec = (g₀ i).symplecticVec := fun i ↦ by
        dsimp only [gs]; split_ifs <;> simp
      have hgs_sq : ∀ i, gs i * gs i = 1 := fun i ↦ by
        dsimp only [gs]
        split_ifs
        · exact hg₀_sq i
        · have hcomm : PauliOp.negOne * g₀ i = g₀ i * PauliOp.negOne := by
            ext q <;> simp [add_comm]
          have hneg : (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
            ext q
            · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                Pi.zero_apply, PauliOp.xVec_negOne, mul_zero, Finset.sum_const_zero,
                ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one]
              decide
            · simp
            · simp
          calc PauliOp.negOne * g₀ i * (PauliOp.negOne * g₀ i)
              = (PauliOp.negOne * PauliOp.negOne) * (g₀ i * g₀ i) := by
                  rw [mul_assoc, ← mul_assoc (g₀ i), ← hcomm]; simp only [mul_assoc]
            _ = 1 := by rw [hneg, hg₀_sq i, one_mul]
      have hgs_comm : ∀ i j, Commute (gs i) (gs j) := fun i j ↦ by
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, hgs_symp i, hgs_symp j,
          ← PauliOp.commute_iff_symplecticInner_eq_zero]
        exact hg₀_comm i j
      have hgs_ind : LinearIndependent (ZMod 2) (fun i ↦ (gs i).symplecticVec) := by
        have hfn : (fun i ↦ (gs i).symplecticVec) = fun i ↦ (g₀ i).symplecticVec :=
          funext hgs_symp
        rwa [hfn]
      let S := stabilizerOfGenerators gs hgs_sq hgs_comm hgs_ind
      have hS_symp : S.symplecticSubspace = L.1 := by
        rw [symplecticSubspace_stabilizerOfGenerators]
        have hfn : (fun i ↦ (gs i).symplecticVec) = fun i ↦ (g₀ i).symplecticVec :=
          funext hgs_symp
        rw [hfn, hspan_g₀]
      ⟨⟨S, stabilizerRank_stabilizerOfGenerators gs hgs_sq hgs_comm hgs_ind⟩, hS_symp⟩
  classical
  let e : {T : MaxStabilizer n // T.1.symplecticSubspace = L.1} ≃ (Fin n → ZMod 2) :=
    { toFun := fun T i ↦ if g₀ i ∈ T.1.1.stabilizer then 0 else 1
      invFun := mkStab
      left_inv := fun ⟨⟨T, hT_rk⟩, hT_symp⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        set s : Fin n → ZMod 2 := fun i ↦ if g₀ i ∈ T.stabilizer then 0 else 1
        have hmem_T : ∀ i, (if s i = 0 then g₀ i else PauliOp.negOne * g₀ i) ∈ T.stabilizer := by
          intro i
          by_cases h0 : g₀ i ∈ T.stabilizer
          · simp [s, h0]
          · have hs1 : s i = 1 := by simp [s, h0]
            simp only [hs1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
            have hv : (g₀ i).symplecticVec ∈ T.symplecticSubspace := by
              rw [hT_symp]; simp [g₀, PauliOp.symplecticVec_ofLocalFactors]
            rcases T.mem_symplecticSubspace_iff.mp hv with ⟨P, hP, hPsymp⟩
            have hPsq : P * P = 1 := T.mul_self_eq_one hP
            have hcases : P = g₀ i ∨ P = PauliOp.negOne * g₀ i := by
              have hx : P.xVec = (g₀ i).xVec := funext fun q ↦ by
                have := congrArg Prod.fst (congrFun hPsymp q)
                simpa [PauliOp.symplecticVec_apply] using this
              have hz : P.zVec = (g₀ i).zVec := funext fun q ↦ by
                have := congrArg Prod.snd (congrFun hPsymp q)
                simpa [PauliOp.symplecticVec_apply] using this
              have h1 := congrArg PauliOp.phase hPsq
              have h2 := congrArg PauliOp.phase (hg₀_sq i)
              simp only [PauliOp.phase_mul, PauliOp.phase_one, hx, hz] at h1 h2
              have hdiff : 2 * (P.phase - (g₀ i).phase) = 0 := by linear_combination h1 - h2
              have hd : P.phase - (g₀ i).phase = 0 ∨ P.phase - (g₀ i).phase = 2 := by
                revert hdiff; generalize P.phase - (g₀ i).phase = d; revert d; decide
              rcases hd with hd | hd
              · left; ext q
                · exact sub_eq_zero.mp hd
                · exact congrFun hx q
                · exact congrFun hz q
              · right; ext q
                · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                    Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
                    Nat.cast_zero, mul_zero, add_zero]
                  have : P.phase = (g₀ i).phase + 2 := eq_add_of_sub_eq' hd
                  rw [this]; ring
                · simp [hx]
                · simp [hz]
            rcases hcases with rfl | rfl
            · exact (h0 hP).elim
            · exact hP
        have hle : (mkStab s).1.1.stabilizer ≤ T.stabilizer := by
          intro P hP
          rw [show (mkStab s).1.1 =
              stabilizerOfGenerators (fun i ↦ if s i = 0 then g₀ i else PauliOp.negOne * g₀ i)
                _ _ _ from rfl, mem_stabilizerOfGenerators_iff] at hP
          rcases hP with ⟨c, rfl⟩
          let gs : Fin n → PauliOp (Fin n) := fun i ↦
            if s i = 0 then g₀ i else PauliOp.negOne * g₀ i
          have hgs_sq : ∀ i, gs i * gs i = 1 := fun i ↦ by
            dsimp only [gs]
            split_ifs
            · exact hg₀_sq i
            · have hcomm : PauliOp.negOne * g₀ i = g₀ i * PauliOp.negOne := by
                ext q <;> simp [add_comm]
              have hneg : (PauliOp.negOne (ι := Fin n)) * PauliOp.negOne = 1 := by
                ext q
                · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                    Pi.zero_apply, PauliOp.xVec_negOne, mul_zero, Finset.sum_const_zero,
                    ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one]
                  decide
                · simp
                · simp
              calc PauliOp.negOne * g₀ i * (PauliOp.negOne * g₀ i)
                  = (PauliOp.negOne * PauliOp.negOne) * (g₀ i * g₀ i) := by
                      rw [mul_assoc, ← mul_assoc (g₀ i), ← hcomm]; simp only [mul_assoc]
                _ = 1 := by rw [hneg, hg₀_sq i, one_mul]
          have hgs_comm : ∀ i j, Commute (gs i) (gs j) := fun i j ↦
            T.comm_stabilizer (hmem_T i) (hmem_T j)
          have hdecomp : ∀ (t : Finset (Fin n)),
              pauliProd gs (∑ i ∈ t, Pi.single i (1 : ZMod 2)) ∈ T.stabilizer := by
            intro t
            induction t using Finset.induction with
            | empty => simp [pauliProd_zero, T.stabilizer.one_mem]
            | @insert a t ha iht =>
                rw [Finset.sum_insert ha, ← pauliProd_mul gs hgs_sq hgs_comm, pauliProd_single]
                exact T.stabilizer.mul_mem (hmem_T a) iht
          have hc_eq : c =
              ∑ i ∈ Finset.univ.filter (fun i ↦ c i = 1), Pi.single i (1 : ZMod 2) := by
            ext i
            rw [Finset.sum_apply]
            by_cases hi : c i = 1
            · rw [Finset.sum_eq_single i]
              · simp [hi]
              · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
              · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
            · have hi0 : c i = 0 := (zmod2_cases (c i)).resolve_right hi
              rw [hi0, Finset.sum_eq_zero]
              intro j hj
              have hji : j ≠ i := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)
              simp [Pi.single_eq_of_ne (Ne.symm hji)]
          rw [hc_eq]
          exact hdecomp _
        have hstab_eq : (mkStab s).1.1.stabilizer = T.stabilizer := by
          let f1 : Finset (PauliOp (Fin n)) :=
            Finset.univ.filter fun P ↦ P ∈ (mkStab s).1.1.stabilizer
          let f2 : Finset (PauliOp (Fin n)) :=
            Finset.univ.filter fun P ↦ P ∈ T.stabilizer
          have hsub : f1 ⊆ f2 := fun P hP ↦ by
            simp only [f1, f2, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
            exact hle hP
          have hc1 : f1.card = 2 ^ n := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
              natCard_stabilizer_eq_two_pow_rank, (mkStab s).1.2]
          have hc2 : f2.card = 2 ^ n := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
              natCard_stabilizer_eq_two_pow_rank, hT_rk]
          have hfeq : f1 = f2 := Finset.eq_of_subset_of_card_le hsub (by omega)
          ext P
          have hmem := Finset.ext_iff.mp hfeq P
          simpa [f1, f2] using hmem
        cases hmk : (mkStab s).1.1
        cases T
        simp only [StabilizerCode.mk.injEq]
        rw [hmk] at hstab_eq
        exact hstab_eq
      right_inv := fun s ↦ by
        ext i
        have hgen_mem : (if s i = 0 then g₀ i else PauliOp.negOne * g₀ i) ∈
            (mkStab s).1.1.stabilizer := by
          dsimp only [mkStab]
          exact generator_mem_stabilizerOfGenerators _ _ _ _ i
        rcases zmod2_cases (s i) with h0 | h1
        · have hmem : g₀ i ∈ (mkStab s).1.1.stabilizer := by simpa [h0] using hgen_mem
          simp [hmem, h0]
        · have hnot : g₀ i ∉ (mkStab s).1.1.stabilizer := by
            intro hmem
            have hneg_mem : PauliOp.negOne * g₀ i ∈ (mkStab s).1.1.stabilizer := by
              simpa [h1] using hgen_mem
            have hbad : PauliOp.negOne ∈ (mkStab s).1.1.stabilizer := by
              have hprod := (mkStab s).1.1.stabilizer.mul_mem hneg_mem hmem
              rwa [mul_assoc, hg₀_sq i, mul_one] at hprod
            exact (mkStab s).1.1.negOne_notMem hbad
          simp [hnot, h1] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The symplectic subspace of any stabilizer code is isotropic. -/
theorem isIsotropic_symplecticSubspace {n : ℕ} (S : StabilizerCode (Fin n)) :
    IsIsotropic S.symplecticSubspace := fun u hu v hv ↦ by
  rw [← PauliOp.symplecticBilin_apply]
  exact S.symplecticSubspace_le_orthogonal hv u hu

/-- For any predicate `P` on Lagrangian subspaces, the uniform probability over `MaxStabilizer n`
equals the uniform probability over `Lagrangian n`. -/
theorem uniformMaxStabilizer_prob_symplectic {n : ℕ} (P : Lagrangian n → Prop) :
    ((uniformMaxStabilizer n).toOuterMeasure
      {T : MaxStabilizer n |
        P ⟨T.1.symplecticSubspace, isIsotropic_symplecticSubspace T.1, T.2⟩}).toReal =
      (Nat.card {L : Lagrangian n // P L} : ℝ) / (Nat.card (Lagrangian n) : ℝ) := by
  classical
  let proj : MaxStabilizer n → Lagrangian n := fun T ↦
    ⟨T.1.symplecticSubspace, isIsotropic_symplecticSubspace T.1, T.2⟩
  have htot : Nat.card (MaxStabilizer n) = Nat.card (Lagrangian n) * 2 ^ n := by
    let e : MaxStabilizer n ≃ Σ L : Lagrangian n, {T : MaxStabilizer n // proj T = L} :=
      (Equiv.sigmaFiberEquiv proj).symm
    let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
    let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ L : Lagrangian n, Fintype.card {T : MaxStabilizer n // proj T = L} = 2 ^ n := by
      intro L
      rw [← Nat.card_eq_fintype_card]
      have heq : {T : MaxStabilizer n // proj T = L} ≃
          {T : MaxStabilizer n // T.1.symplecticSubspace = L.1} :=
        { toFun := fun ⟨T, h⟩ ↦ ⟨T, congrArg Subtype.val h⟩
          invFun := fun ⟨T, h⟩ ↦ ⟨T, Subtype.ext h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, natCard_fiber_maxStabilizer]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hev : Nat.card {T : MaxStabilizer n // P (proj T)} =
      Nat.card {L : Lagrangian n // P L} * 2 ^ n := by
    let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
    let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
    let e : {T : MaxStabilizer n // P (proj T)} ≃
        Σ L : {L : Lagrangian n // P L}, {T : MaxStabilizer n // proj T = L.1} :=
      { toFun := fun ⟨T, hT⟩ ↦ ⟨⟨proj T, hT⟩, ⟨T, rfl⟩⟩
        invFun := fun ⟨⟨L, hL⟩, ⟨T, hTL⟩⟩ ↦ ⟨T, hTL ▸ hL⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨L, hL⟩, ⟨T, hTL⟩⟩
          dsimp only at hTL ⊢
          subst hTL
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ L : {L : Lagrangian n // P L},
        Fintype.card {T : MaxStabilizer n // proj T = L.1} = 2 ^ n := by
      intro L
      rw [← Nat.card_eq_fintype_card]
      have heq : {T : MaxStabilizer n // proj T = L.1} ≃
          {T : MaxStabilizer n // T.1.symplecticSubspace = L.1.1} :=
        { toFun := fun ⟨T, h⟩ ↦ ⟨T, congrArg Subtype.val h⟩
          invFun := fun ⟨T, h⟩ ↦ ⟨T, Subtype.ext h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, natCard_fiber_maxStabilizer]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [uniformMaxStabilizer_toOuterMeasure_toReal]
  change (Nat.card {T : MaxStabilizer n // P (proj T)} : ℝ) /
      (Nat.card (MaxStabilizer n) : ℝ) = _
  rw [hev, htot]
  push_cast
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ h2ne

/-- Exact probability that an arbitrary isotropic subspace `W` of dimension `r` intersects a
uniformly random rank-`n` stabilizer group trivially. -/
theorem prob_symplectic_disjoint_eq {n r : ℕ} (hr : r ≤ n) (W : IsoSubspace n r) :
    ((uniformMaxStabilizer n).toOuterMeasure
      {T : MaxStabilizer n | W.1 ⊓ T.1.symplecticSubspace = ⊥}).toReal =
      ∏ j : Fin r, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1)) := by
  have h := uniformMaxStabilizer_prob_symplectic (n := n) (fun L ↦ W.1 ⊓ L.1 = ⊥)
  simpa only [disjoint_lagrangian_ratio hr W] using h

/-- Exact probability that a stabilizer group `S` of rank `r` has trivial intersection with a
uniformly random rank-`n` stabilizer group `T`. -/
theorem prob_stabilizerInter_eq_one {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) :
    ((uniformMaxStabilizer n).toOuterMeasure
      {T : MaxStabilizer n | stabilizerInter S T.1 = {1}}).toReal =
      ∏ j : Fin r, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1)) := by
  let W : IsoSubspace n r := ⟨S.symplecticSubspace, isIsotropic_symplecticSubspace S, hr⟩
  have hset : {T : MaxStabilizer n | stabilizerInter S T.1 = {1}} =
      {T : MaxStabilizer n | W.1 ⊓ T.1.symplecticSubspace = ⊥} := by
    ext T
    change stabilizerInter S T.1 = {1} ↔ S.symplecticSubspace ⊓ T.1.symplecticSubspace = ⊥
    rw [← not_iff_not]
    exact stabilizerInter_ne_one_iff_symplectic S T.1
  rw [hset]
  exact prob_symplectic_disjoint_eq (hr ▸ stabilizerRank_le S) W

/-- **Lemma 7** (`\label{lemma:dn}`, `main.tex:430-480`):
Let $\mathcal{S} \subset \mathcal{G}_n$ be a stabilizer group of rank $r > 0$
($|\mathcal{S}| = 2^r$). For a uniformly random rank-$n$ stabilizer group
$\mathcal{T} \subset \mathcal{G}_n$,
$\Pr_{\mathcal{T}}[\mathcal{S} \cap \mathcal{T} \neq \{I\}] \ge \frac{1}{2^{n-r+1} + 1}$. -/
theorem lemma_dn {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (hrpos : 0 < r) :
    (1 : ℝ) / ((2 : ℝ) ^ (n - r + 1) + 1) ≤
      ((uniformMaxStabilizer n).toOuterMeasure
        {T : MaxStabilizer n | stabilizerInter S T.1 ≠ {1}}).toReal := by
  classical
  let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
  let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
  let _ : Nonempty (MaxStabilizer n) := nonempty_maxStabilizer n
  have hcompl :
      ((uniformMaxStabilizer n).toOuterMeasure
          {T : MaxStabilizer n | stabilizerInter S T.1 ≠ {1}}).toReal =
        1 - ((uniformMaxStabilizer n).toOuterMeasure
          {T : MaxStabilizer n | stabilizerInter S T.1 = {1}}).toReal := by
    rw [uniformMaxStabilizer_toOuterMeasure_toReal, uniformMaxStabilizer_toOuterMeasure_toReal]
    have hcard_add :
        Nat.card {T : MaxStabilizer n //
            T ∈ {T : MaxStabilizer n | stabilizerInter S T.1 ≠ {1}}} +
          Nat.card {T : MaxStabilizer n //
            T ∈ {T : MaxStabilizer n | stabilizerInter S T.1 = {1}}} =
          Nat.card (MaxStabilizer n) := by
      simp only [Nat.card_eq_fintype_card]
      have hc := Fintype.card_subtype_compl (fun T : MaxStabilizer n ↦ stabilizerInter S T.1 = {1})
      have hle := Fintype.card_subtype_le (fun T : MaxStabilizer n ↦ stabilizerInter S T.1 = {1})
      change Fintype.card {T : MaxStabilizer n // ¬ stabilizerInter S T.1 = {1}} +
          Fintype.card {T : MaxStabilizer n // stabilizerInter S T.1 = {1}} =
        Fintype.card (MaxStabilizer n)
      omega
    have hpos : (0 : ℝ) < Nat.card (MaxStabilizer n) := by
      exact_mod_cast @Nat.card_pos _ (nonempty_maxStabilizer n) _
    have hR :
        (Nat.card {T : MaxStabilizer n //
            T ∈ {T : MaxStabilizer n | stabilizerInter S T.1 ≠ {1}}} : ℝ) +
          (Nat.card {T : MaxStabilizer n //
            T ∈ {T : MaxStabilizer n | stabilizerInter S T.1 = {1}}} : ℝ) =
          (Nat.card (MaxStabilizer n) : ℝ) := by exact_mod_cast hcard_add
    field_simp [hpos.ne']
    linarith
  rw [hcompl, prob_stabilizerInter_eq_one S hr]
  have hr_le : r ≤ n := hr ▸ stabilizerRank_le S
  let last : Fin r := ⟨r - 1, by omega⟩
  have hterm_le1 : ∀ j : Fin r, (2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1) ≤ 1 := by
    intro j; rw [div_le_one (by positivity)]; linarith
  have hterm_nn : ∀ j : Fin r, 0 ≤ (2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1) := by
    intro j; positivity
  have hprod_le :
      (∏ j : Fin r, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1))) ≤
        (2 : ℝ) ^ (n - r + 1) / ((2 : ℝ) ^ (n - r + 1) + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hrest_le1 :
        (∏ j ∈ Finset.univ.erase last,
          ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1))) ≤ 1 :=
      finset_prod_le_one _ _ (fun j _ ↦ hterm_nn j) (fun j _ ↦ hterm_le1 j)
    have hidx : n - last.1 = n - r + 1 := by dsimp [last]; omega
    rw [hidx]
    calc (2 : ℝ) ^ (n - r + 1) / ((2 : ℝ) ^ (n - r + 1) + 1) *
          ∏ j ∈ Finset.univ.erase last, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1))
        ≤ (2 : ℝ) ^ (n - r + 1) / ((2 : ℝ) ^ (n - r + 1) + 1) * 1 :=
            mul_le_mul_of_nonneg_left hrest_le1 (by positivity)
      _ = (2 : ℝ) ^ (n - r + 1) / ((2 : ℝ) ^ (n - r + 1) + 1) := mul_one _
  have hsub : 1 - (2 : ℝ) ^ (n - r + 1) / ((2 : ℝ) ^ (n - r + 1) + 1) =
      1 / ((2 : ℝ) ^ (n - r + 1) + 1) := by
    have hden : (2 : ℝ) ^ (n - r + 1) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  linarith

/-! ### 3. Strict subspace progress lower bound (for Theorem 8) -/

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
      have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
      have hih := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦
        h0 i (Finset.mem_insert_of_mem hi)
      nlinarith

/-- **Subspace-progress lower bound** (`main.tex:535-545`):
For any stabilizer group `S` of rank `r > 0` and any proper subspace
`U < S.symplecticSubspace`, a uniformly random rank-`n` stabilizer group `T` satisfies
$\Pr_T[\mathrm{symp}(S) \cap \mathrm{symp}(T) \not\subseteq U] \ge
\frac{1}{2(2^{n-r+1} + 1)}$. -/
theorem prob_stabilizerInter_not_subset_ge {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (hrpos : 0 < r)
    {U : Submodule (ZMod 2) (SymplecticSpace n)} (hU : U < S.symplecticSubspace) :
    (1 : ℝ) / (2 * ((2 : ℝ) ^ (n - r + 1) + 1)) ≤
      ((uniformMaxStabilizer n).toOuterMeasure
        {T : MaxStabilizer n | ¬ (S.symplecticSubspace ⊓ T.1.symplecticSubspace ≤ U)}).toReal := by
  classical
  let _ : Finite (MaxStabilizer n) := finite_maxStabilizer n
  let _ : Fintype (MaxStabilizer n) := Fintype.ofFinite (MaxStabilizer n)
  let _ : Nonempty (MaxStabilizer n) := nonempty_maxStabilizer n
  have hr_le : r ≤ n := hr ▸ stabilizerRank_le S
  let r' : ℕ := Module.finrank (ZMod 2) U
  have hr'_lt : r' < r := hr ▸ Submodule.finrank_lt_finrank_of_lt hU
  let W_iso : IsoSubspace n r := ⟨S.symplecticSubspace, isIsotropic_symplecticSubspace S, hr⟩
  let U_iso : IsoSubspace n r' :=
    ⟨U, fun u hu v hv ↦ W_iso.2.1 u (hU.le hu) v (hU.le hv), rfl⟩
  have hsub_prob :
      ((uniformMaxStabilizer n).toOuterMeasure
          {T : MaxStabilizer n | U_iso.1 ⊓ T.1.symplecticSubspace = ⊥}).toReal -
        ((uniformMaxStabilizer n).toOuterMeasure
          {T : MaxStabilizer n | W_iso.1 ⊓ T.1.symplecticSubspace = ⊥}).toReal ≤
        ((uniformMaxStabilizer n).toOuterMeasure
          {T : MaxStabilizer n |
            ¬ (S.symplecticSubspace ⊓ T.1.symplecticSubspace ≤ U)}).toReal := by
    rw [uniformMaxStabilizer_toOuterMeasure_toReal, uniformMaxStabilizer_toOuterMeasure_toReal,
      uniformMaxStabilizer_toOuterMeasure_toReal, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let sU := Finset.univ.filter fun T : MaxStabilizer n ↦ U_iso.1 ⊓ T.1.symplecticSubspace = ⊥
    let sW := Finset.univ.filter fun T : MaxStabilizer n ↦ W_iso.1 ⊓ T.1.symplecticSubspace = ⊥
    let sGood := Finset.univ.filter fun T : MaxStabilizer n ↦
      ¬ (S.symplecticSubspace ⊓ T.1.symplecticSubspace ≤ U)
    have hWU : sW ⊆ sU := fun T hT ↦ by
      simp only [sW, sU, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact eq_bot_iff.mpr (hT ▸ inf_le_inf_right _ hU.le)
    have hsdiff_sub : sU \ sW ⊆ sGood := fun T hT ↦ by
      simp only [sU, sW, sGood, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hT ⊢
      intro hle
      apply hT.2
      apply le_antisymm _ bot_le
      calc W_iso.1 ⊓ T.1.symplecticSubspace
          ≤ U_iso.1 ⊓ T.1.symplecticSubspace := le_inf hle inf_le_right
        _ = ⊥ := hT.1
    have hcard_le : sU.card - sW.card ≤ sGood.card := by
      rw [← Finset.card_sdiff_of_subset hWU]
      exact Finset.card_le_card hsdiff_sub
    have hcard_leR : (sU.card : ℝ) - (sW.card : ℝ) ≤ (sGood.card : ℝ) := by
      have h1 : sW.card ≤ sU.card := Finset.card_le_card hWU
      have h2 : ((sU.card - sW.card : ℕ) : ℝ) ≤ (sGood.card : ℝ) := by exact_mod_cast hcard_le
      rwa [Nat.cast_sub h1] at h2
    have hUeq : Nat.card {T : MaxStabilizer n //
        T ∈ {T : MaxStabilizer n | U_iso.1 ⊓ T.1.symplecticSubspace = ⊥}} = sU.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    have hWeq : Nat.card {T : MaxStabilizer n //
        T ∈ {T : MaxStabilizer n | W_iso.1 ⊓ T.1.symplecticSubspace = ⊥}} = sW.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    have hGeq : Nat.card {T : MaxStabilizer n //
        T ∈ {T : MaxStabilizer n |
          ¬ (S.symplecticSubspace ⊓ T.1.symplecticSubspace ≤ U)}} = sGood.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    rw [hUeq, hWeq, hGeq]
    exact hcard_leR
  rw [prob_symplectic_disjoint_eq (by omega) U_iso,
    prob_symplectic_disjoint_eq hr_le W_iso] at hsub_prob
  let f : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (n - j) / ((2 : ℝ) ^ (n - j) + 1)
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ by dsimp [f]; positivity
  have hf_le1 : ∀ j, f j ≤ 1 := fun j ↦ by dsimp [f]; rw [div_le_one (by positivity)]; linarith
  have hprod_fin : ∀ m : ℕ,
      (∏ j : Fin m, ((2 : ℝ) ^ (n - j.1) / ((2 : ℝ) ^ (n - j.1) + 1))) =
        ∏ j ∈ Finset.range m, f j := fun m ↦
    Fin.prod_univ_eq_prod_range f m
  rw [hprod_fin r', hprod_fin r] at hsub_prob
  have hP_ge : (∏ j ∈ Finset.range (r - 1), f j) ≤ ∏ j ∈ Finset.range r', f j := by
    have hsub : Finset.range r' ⊆ Finset.range (r - 1) := Finset.range_mono (by omega)
    rw [← Finset.prod_sdiff hsub]
    have hrest : (∏ j ∈ Finset.range (r - 1) \ Finset.range r', f j) ≤ 1 :=
      finset_prod_le_one _ _ (fun j _ ↦ hf_nn j) (fun j _ ↦ hf_le1 j)
    have hnn : 0 ≤ ∏ j ∈ Finset.range r', f j := Finset.prod_nonneg fun j _ ↦ hf_nn j
    nlinarith
  have hPr_eq : (∏ j ∈ Finset.range r, f j) = (∏ j ∈ Finset.range (r - 1), f j) * f (r - 1) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, Finset.prod_range_succ]
  have hprefix_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range (r - 1), f j := by
    have hstep1 : (∏ j ∈ Finset.range (r - 1), (1 - (1 / 2 : ℝ) ^ (n - j))) ≤
        ∏ j ∈ Finset.range (r - 1), f j := by
      refine finset_prod_le_prod _ _ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have h1 : (1 / 2 : ℝ) ^ (n - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · dsimp only [f]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - j) := by positivity
        rw [one_div, inv_pow, le_div_iff₀ (by positivity)]
        have hmul : ((2 : ℝ) ^ (n - j))⁻¹ * (2 : ℝ) ^ (n - j) = 1 := inv_mul_cancel₀ hpow_pos.ne'
        nlinarith [inv_pos.mpr hpow_pos]
    have hstep2 : 1 - ∑ j ∈ Finset.range (r - 1), (1 / 2 : ℝ) ^ (n - j) ≤
        ∏ j ∈ Finset.range (r - 1), (1 - (1 / 2 : ℝ) ^ (n - j)) :=
      prod_one_sub_ge_one_sub_sum _ _
        (fun j _ ↦ by positivity) (fun j _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
    have hsum_le : (∑ j ∈ Finset.range (r - 1), (1 / 2 : ℝ) ^ (n - j)) ≤ 1 / 2 := by
      have hinj : ∀ j ∈ Finset.range (r - 1), n - j ∈ Finset.Ico 2 (n + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      have hsum_sub :
          (∑ j ∈ Finset.range (r - 1), (1 / 2 : ℝ) ^ (n - j)) ≤
            ∑ k ∈ Finset.Ico 2 (n + 1), (1 / 2 : ℝ) ^ k := by
        calc (∑ j ∈ Finset.range (r - 1), (1 / 2 : ℝ) ^ (n - j))
            = ∑ k ∈ (Finset.range (r - 1)).image (fun j ↦ n - j), (1 / 2 : ℝ) ^ k := by
                symm
                refine Finset.sum_image fun a ha b hb hab ↦ ?_
                simp only [Finset.mem_coe, Finset.mem_range] at ha hb
                omega
          _ ≤ ∑ k ∈ Finset.Ico 2 (n + 1), (1 / 2 : ℝ) ^ k := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
                exact hinj j hj
      have hgeom : (∑ k ∈ Finset.Ico 2 (n + 1), (1 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
        by_cases h2 : 2 ≤ n + 1
        · have hexact : ∀ d : ℕ,
              (∑ k ∈ Finset.Ico 2 (2 + d), (1 / 2 : ℝ) ^ k) =
                1 / 2 - (1 / 2 : ℝ) ^ (1 + d) := by
            intro d
            induction d with
            | zero => simp
            | succ d ihd =>
                have hico : Finset.Ico 2 (2 + (d + 1)) =
                    insert (2 + d) (Finset.Ico 2 (2 + d)) := by
                  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                have hnot : (2 + d) ∉ Finset.Ico 2 (2 + d) := by simp
                rw [hico, Finset.sum_insert hnot, ihd]
                have hpow : (1 / 2 : ℝ) ^ (2 + d) = (1 / 2 : ℝ) ^ (1 + d) * (1 / 2) := by
                  rw [show 2 + d = (1 + d) + 1 by omega, pow_succ]
                rw [hpow, show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]
                ring
          have hform := hexact (n + 1 - 2)
          rw [show 2 + (n + 1 - 2) = n + 1 by omega] at hform
          rw [hform]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + (n + 1 - 2)) := by positivity
          linarith
        · have hempty : Finset.Ico 2 (n + 1) = ∅ := by
            ext k; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]; norm_num
      exact hsum_sub.trans hgeom
    linarith
  have h1sub : 1 - f (r - 1) = 1 / ((2 : ℝ) ^ (n - r + 1) + 1) := by
    dsimp only [f]
    have hidx : n - (r - 1) = n - r + 1 := by omega
    rw [hidx]
    have hden : (2 : ℝ) ^ (n - r + 1) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hdiff_ge :
      (1 : ℝ) / (2 * ((2 : ℝ) ^ (n - r + 1) + 1)) ≤
        (∏ j ∈ Finset.range r', f j) - ∏ j ∈ Finset.range r, f j := by
    rw [hPr_eq]
    have hpos : 0 ≤ 1 - f (r - 1) := by rw [h1sub]; positivity
    calc (1 : ℝ) / (2 * ((2 : ℝ) ^ (n - r + 1) + 1))
        = (1 / 2 : ℝ) * (1 - f (r - 1)) := by
            rw [h1sub]
            have hden : (2 : ℝ) ^ (n - r + 1) + 1 ≠ 0 := by positivity
            field_simp [hden]
      _ ≤ (∏ j ∈ Finset.range (r - 1), f j) * (1 - f (r - 1)) :=
          mul_le_mul_of_nonneg_right hprefix_ge hpos
      _ = (∏ j ∈ Finset.range (r - 1), f j) -
            (∏ j ∈ Finset.range (r - 1), f j) * f (r - 1) := by ring
      _ ≤ (∏ j ∈ Finset.range r', f j) -
            (∏ j ∈ Finset.range (r - 1), f j) * f (r - 1) := by linarith
  exact hdiff_ge.trans hsub_prob

end

end Papers.arxiv_2308_07014
