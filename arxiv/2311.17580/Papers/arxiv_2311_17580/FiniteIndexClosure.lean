module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Ergodic.AmenableDecomposition
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2311_17580.ErgodicClosure
public import Papers.arxiv_2311_17580.SubgroupClosure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Index Subgroup Inheritance of the Scaling Entropy Growth Gap

This module proves that if $H$ is a finite-index subgroup of a countable amenable group $G$ and $G$
has a scaling entropy growth gap, then $H$ also has a scaling entropy growth gap. Starting from a
two-sided Følner sequence $\{W_n\}$ in $G$, we pass to a subsequence concentrating on a single
right coset $H g_{i_0}$, extract a left Følner sequence $F_m = W'_{m} g_{i_0}^{-1} \cap H$ in
$H$, approximate $W'_m$ by $\widetilde{W}_m = \bigsqcup_{i=1}^k F_m g_i$, and compare the scaling
entropy of any essentially free p.m.p. action $\alpha$ of $H$ along $\{F_m\}$ with that of its
coinduced action $\beta$ of $G$ on $(X^k, \mu^{\otimes k})$ along $\{\widetilde{W}_m\}$ via the
Petrov–Zatitskiy upper averaging bound.

## Main declarations

- `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_of_finiteIndex`: inheritance of the scaling
  entropy growth gap from a countable amenable group to any finite-index subgroup.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 3 (`lines 390–431`):
  - Proposition 11: `hasScalingEntropyGapGroup_of_finiteIndex`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Finset Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

/-! ### Right-coset transversal and two-sided Følner decomposition -/

section FiniteIndexFoelner

/-- Existence of a finite right-coset transversal `s : Fin k → G` for a finite-index subgroup
`H ≤ G` with `0 < k` and `s ⟨0, hk⟩ = 1`, giving unique decompositions `g = h * s i`. -/
private lemma exists_rightTransversal {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ (k : ℕ) (hk : 0 < k) (s : Fin k → G),
      s ⟨0, hk⟩ = 1 ∧ ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2 := by
  classical
  let R := Quotient (QuotientGroup.rightRel H)
  let eR : R ≃ G ⧸ H := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  let _ : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let _ : Fintype R := Fintype.ofEquiv (G ⧸ H) eR.symm
  have _ : Nonempty R := ⟨Quotient.mk'' 1⟩
  let k : ℕ := Fintype.card R
  have hk : 0 < k := Fintype.card_pos
  let q₀ : R := Quotient.mk'' 1
  let e₀ : Fin k ≃ R := (Fintype.equivFin R).symm
  let eFin : Fin k ≃ R := (Equiv.swap ⟨0, hk⟩ (e₀.symm q₀)).trans e₀
  let s : Fin k → G := fun i ↦ if i = ⟨0, hk⟩ then 1 else (eFin i).out
  have hs0 : s ⟨0, hk⟩ = 1 := by dsimp only [s]; simp
  have hs_mk : ∀ i : Fin k, Quotient.mk'' (s i) = eFin i := fun i ↦ by
    dsimp only [s]; split_ifs with hi
    · subst hi; simp [eFin, q₀]
    · exact Quotient.out_eq' (eFin i)
  refine ⟨k, hk, s, hs0, fun g ↦ ?_⟩
  let i₀ : Fin k := eFin.symm (Quotient.mk'' g)
  have hmemH : g * (s i₀)⁻¹ ∈ H := (QuotientGroup.rightRel_apply).mp
    (Quotient.exact' ((hs_mk i₀).trans (eFin.apply_symm_apply (Quotient.mk'' g))))
  refine ⟨(⟨g * (s i₀)⁻¹, hmemH⟩, i₀), by simp, ?_⟩
  rintro ⟨h, i⟩ rfl
  have hrel' : (QuotientGroup.rightRel H) (s i) ((h : G) * s i) :=
    (QuotientGroup.rightRel_apply).mpr (by simp)
  have hi_eq : i = i₀ := eFin.injective
    ((hs_mk i).symm.trans ((Quotient.sound' hrel').trans (eFin.apply_symm_apply _).symm))
  exact Prod.ext (Subtype.ext (by dsimp only; rw [hi_eq, mul_inv_cancel_right])) hi_eq

/-- Unique right-coset decomposition `g = (cosetDecomp hs g).1 * s (cosetDecomp hs g).2`. -/
private noncomputable def cosetDecomp {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2) (g : G) :
    H × Fin k := (hs g).exists.choose

private lemma cosetDecomp_spec {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2) (g : G) :
    ((cosetDecomp hs g).1 : G) * s (cosetDecomp hs g).2 = g := (hs g).exists.choose_spec.symm

private lemma cosetDecomp_eq_of_eq {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    {h : H} {i : Fin k} {g : G} (heq : (h : G) * s i = g) :
    cosetDecomp hs g = (h, i) := (hs g).unique (cosetDecomp_spec hs g).symm heq.symm

/-- A finite-index subgroup of a group with a scaling entropy growth gap is nontrivial. -/
private lemma nontrivial_of_finiteIndex_of_hasScalingEntropyGapGroup {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hgap : HasScalingEntropyGapGroup G) :
    Nontrivial H := by
  obtain ⟨k, _, s, _, hs⟩ := exists_rightTransversal H
  let e : G ≃ H × Fin k :=
    { toFun := cosetDecomp hs, invFun := fun p ↦ (p.1 : G) * s p.2
      left_inv := cosetDecomp_spec hs, right_inv := fun _ ↦ cosetDecomp_eq_of_eq hs rfl }
  rw [← not_subsingleton_iff_nontrivial]; intro _
  have _ : Finite H := Finite.of_subsingleton
  have _ : Finite G := Finite.of_equiv (H × Fin k) e.symm
  exact not_hasScalingEntropyGapGroup_of_finite G hgap

/-- Extracts a subsequence `φ : ℕ → ℕ` of a two-sided Følner sequence `W` concentrating on a
single right coset `H * s i₀`, producing a left Følner sequence `F` in `H` and a left Følner
sequence `Wtilde` in `G` given by `Wtilde m = F m * {s i | i : Fin k}`. -/
private lemma exists_subseq_coset_foelner {G : Type*} [Group G] [DecidableEq G] {H : Subgroup G}
    {k : ℕ} (hk : 0 < k) {s : Fin k → G}
    (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    {W : ℕ → Finset G} (hW : Group.IsBiFoelnerSeq W) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → Finset H) (Wtilde : ℕ → Finset G),
      StrictMono φ ∧ Group.IsFoelnerSeq F ∧ Group.IsFoelnerSeq Wtilde ∧
      ∀ m : ℕ, Wtilde m =
        (F m ×ˢ (Finset.univ : Finset (Fin k))).image fun p : H × Fin k ↦ (p.1 : G) * s p.2 := by
  let piece : ℕ → Fin k → Finset G := fun n i ↦ (W n).filter (fun g ↦ (cosetDecomp hs g).2 = i)
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  choose i_max _ hi_max using fun n ↦
    Finset.exists_max_image Finset.univ (fun i ↦ #(piece n i)) hne_fin
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber i_max
  have hi₀_set : (i_max ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀_inf
  have hex_gt : ∀ prev : ℕ, ∃ n : ℕ, prev < n ∧ i_max n = i₀ := fun prev ↦ by
    obtain ⟨n, hnS, hlt⟩ := hi₀_set.exists_gt prev; exact ⟨n, hlt, hnS⟩
  let φ : ℕ → ℕ := Nat.rec hi₀_set.nonempty.some fun _ prev ↦ (hex_gt prev).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ (hex_gt (φ m)).choose_spec.1
  have hφ_idx : ∀ m : ℕ, i_max (φ m) = i₀ := fun m ↦ by
    cases m with
    | zero => exact hi₀_set.nonempty.some_mem
    | succ m => exact (hex_gt (φ m)).choose_spec.2
  let W' : ℕ → Finset G := W ∘ φ
  have hW' : Group.IsBiFoelnerSeq W' := hW.comp_strictMono hφ_mono
  have hW'_left : Group.IsFoelnerSeq W' := hW'.1
  rw [Group.isBiFoelnerSeq_iff, Group.isFoelnerSeq_iff_finset,
    Group.isRightFoelnerSeq_iff_finset] at hW'
  let F : ℕ → Finset H := fun m ↦ (piece (φ m) i₀).image fun g ↦ (cosetDecomp hs g).1
  have hF_card : ∀ m : ℕ, #(F m) = #(piece (φ m) i₀) := fun m ↦ by
    refine Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ heq ↦ ?_
    rw [← cosetDecomp_spec hs g₁, ← cosetDecomp_spec hs g₂, heq,
      (Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2]
  have hW'_le_kF : ∀ m : ℕ, #(W' m) ≤ k * #(F m) := fun m ↦ by
    calc #(W' m) = ∑ j : Fin k, #(piece (φ m) j) :=
          Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ ≤ ∑ _j : Fin k, #(piece (φ m) i₀) :=
          Finset.sum_le_sum fun j _ ↦ hφ_idx m ▸ hi_max (φ m) j (Finset.mem_univ j)
      _ = k * #(F m) := by simp [hF_card m]
  have hF_ne : ∀ m : ℕ, (F m).Nonempty := fun m ↦ Finset.card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (hW'.1.1 m).card_pos (hW'_le_kF m)))
  have hmem_F : ∀ (m : ℕ) (h : H), h ∈ F m ↔ (h : G) * s i₀ ∈ W' m := fun m h ↦ by
    simp only [F, piece, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun hmem ↦ ⟨(h : G) * s i₀, ⟨hmem, congrArg Prod.snd (cosetDecomp_eq_of_eq hs rfl)⟩,
      congrArg Prod.fst (cosetDecomp_eq_of_eq hs rfl)⟩⟩
    rintro ⟨g, ⟨hgW, hgi⟩, rfl⟩
    have hspec := cosetDecomp_spec hs g
    rw [hgi] at hspec; rwa [hspec]
  have hF_fol : Group.IsFoelnerSeq F := by
    rw [Group.isFoelnerSeq_iff_finset]
    refine ⟨hF_ne, fun h ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hupper : Tendsto
        (fun m ↦ (k : ℝ) * ((#(((h : G) • W' m) ∆ W' m) : ℝ) / #(W' m))) atTop (𝓝 0) := by
      simpa using (hW'.1.2 (h : G)).const_mul (k : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun m ↦ ?_)
    let emb : H ↪ G :=
      ⟨fun x ↦ (x : G) * s i₀, fun x y hxy ↦ Subtype.ext (mul_right_cancel hxy)⟩
    have hmap : ((h • F m) ∆ F m).map emb ⊆ ((h : G) • W' m) ∆ W' m := by
      intro g hg
      rcases Finset.mem_map.mp hg with ⟨x, hx, rfl⟩
      have hsmul_iff : (x : G) * s i₀ ∈ (h : G) • W' m ↔ x ∈ h • F m := by
        simp only [Finset.mem_smul_finset, smul_eq_mul, hmem_F]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, hw_eq⟩
          refine ⟨h⁻¹ * x, ?_, mul_inv_cancel_left h x⟩
          have heq : ((h⁻¹ * x : H) : G) * s i₀ = w := by
            push_cast
            rw [mul_assoc, ← hw_eq, inv_mul_cancel_left]
          rwa [heq]
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(y : G) * s i₀, hy, by push_cast; rw [mul_assoc]⟩
      rw [Finset.mem_symmDiff] at hx ⊢
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact Or.inl ⟨hsmul_iff.mpr hx1, fun hm ↦ hx2 ((hmem_F m x).mpr hm)⟩
      · exact Or.inr ⟨(hmem_F m x).mp hx1, fun hm ↦ hx2 (hsmul_iff.mp hm)⟩
    have hcard_le : #((h • F m) ∆ F m) ≤ #(((h : G) • W' m) ∆ W' m) := by
      simpa only [Finset.card_map] using Finset.card_le_card hmap
    have hFn_pos : (0 : ℝ) < #(F m) := Nat.cast_pos.mpr (hF_ne m).card_pos
    have hWn_pos : (0 : ℝ) < #(W' m) := Nat.cast_pos.mpr (hW'.1.1 m).card_pos
    have hWkF : (#(W' m) : ℝ) ≤ (k : ℝ) * #(F m) := by exact_mod_cast hW'_le_kF m
    calc (#((h • F m) ∆ F m) : ℝ) / #(F m)
      _ ≤ (#(((h : G) • W' m) ∆ W' m) : ℝ) / #(F m) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hFn_pos.le
      _ ≤ (#(((h : G) • W' m) ∆ W' m) : ℝ) / (#(W' m) / (k : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          ((div_le_iff₀ hk_pos).mpr (by linarith))
      _ = (k : ℝ) * ((#(((h : G) • W' m) ∆ W' m) : ℝ) / #(W' m)) := by
        field_simp [hWn_pos.ne', hk_pos.ne']
  let Wtilde : ℕ → Finset G := fun m ↦
    (F m ×ˢ (Finset.univ : Finset (Fin k))).image fun p : H × Fin k ↦ (p.1 : G) * s p.2
  have hmem_Wtilde : ∀ (m : ℕ) (g : G), g ∈ Wtilde m ↔ (cosetDecomp hs g).1 ∈ F m := fun m g ↦ by
    simp only [Wtilde, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
    refine ⟨?_, fun hF ↦ ⟨(cosetDecomp hs g).1, (cosetDecomp hs g).2, hF, cosetDecomp_spec hs g⟩⟩
    rintro ⟨h, i, hhF, rfl⟩
    rwa [congrArg Prod.fst (cosetDecomp_eq_of_eq hs rfl)]
  have hWtilde_fol : Group.IsFoelnerSeq Wtilde := by
    refine hW'_left.of_tendsto_symmDiff (fun m ↦ ((hF_ne m).product hne_fin).image _) ?_
    have hfin_zero : ∀ S : Finset (Fin k),
        Tendsto (fun m ↦ ∑ i ∈ S,
          (#((MulOpposite.op ((s i₀)⁻¹ * s i) • W' m) ∆ W' m) : ℝ) / #(W' m))
          atTop (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        simpa using (hW'.2.2 ((s i₀)⁻¹ * s a)).add ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hfin_zero Finset.univ)
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun m ↦ ?_)
    rw [← Finset.coe_symmDiff, Set.ncard_coe_finset]
    have hsub : Wtilde m ∆ W' m ⊆ Finset.univ.biUnion fun i : Fin k ↦
        (MulOpposite.op ((s i₀)⁻¹ * s i) • W' m) ∆ W' m := by
      intro g hg
      refine Finset.mem_biUnion.mpr ⟨(cosetDecomp hs g).2, Finset.mem_univ _, ?_⟩
      let i := (cosetDecomp hs g).2
      have hshift : g ∈ MulOpposite.op ((s i₀)⁻¹ * s i) • W' m ↔ g ∈ Wtilde m := by
        rw [hmem_Wtilde, hmem_F]
        simp only [Finset.mem_smul_finset]
        have hmul_eq : ((cosetDecomp hs g).1 : G) * s i₀ = g * ((s i)⁻¹ * s i₀) := by
          calc ((cosetDecomp hs g).1 : G) * s i₀
            _ = (((cosetDecomp hs g).1 : G) * s i) * ((s i)⁻¹ * s i₀) := by group
            _ = g * ((s i)⁻¹ * s i₀) := by rw [cosetDecomp_spec hs g]
        rw [hmul_eq]
        refine ⟨?_, fun hmem ↦ ⟨g * ((s i)⁻¹ * s i₀), hmem, by
          change (g * ((s i)⁻¹ * s i₀)) * ((s i₀)⁻¹ * s i) = g; group⟩⟩
        rintro ⟨w, hw, hw_eq⟩
        have h1 : w * ((s i₀)⁻¹ * s i) = g := hw_eq
        have hw' : w = g * ((s i)⁻¹ * s i₀) := by
          calc w = (w * ((s i₀)⁻¹ * s i)) * ((s i)⁻¹ * s i₀) := by group
            _ = g * ((s i)⁻¹ * s i₀) := by rw [h1]
        rwa [← hw']
      rw [Finset.mem_symmDiff] at hg ⊢
      rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · exact Or.inl ⟨hshift.mpr hg1, hg2⟩
      · exact Or.inr ⟨hg1, fun hm ↦ hg2 (hshift.mp hm)⟩
    have hcard_le : #(Wtilde m ∆ W' m) ≤
        ∑ i : Fin k, #((MulOpposite.op ((s i₀)⁻¹ * s i) • W' m) ∆ W' m) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le)
      (Nat.cast_nonneg #(W' m))
  exact ⟨φ, F, Wtilde, hφ_mono, hF_fol, hWtilde_fol, fun _ ↦ rfl⟩

end FiniteIndexFoelner

/-! ### Coinduced action on product spaces and essential faithfulness -/

section CoinducedAction

/-- Coinduced action of `G` on `Fin k → X` from an action of a finite-index subgroup `H ≤ G`
with right-coset transversal `s : Fin k → G`: `(g • y) i = h_i • y (j_i)` where
`s i * g = h_i * s (j_i)`. -/
@[instance_reducible]
private noncomputable def coindMulAction {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    (X : Type*) [MulAction H X] : MulAction G (Fin k → X) where
  smul g y i := (cosetDecomp hs (s i * g)).1 • y (cosetDecomp hs (s i * g)).2
  one_smul y := by
    ext i
    have h1 : cosetDecomp hs (s i * 1) = (1, i) := cosetDecomp_eq_of_eq hs (by simp)
    change (cosetDecomp hs (s i * 1)).1 • y (cosetDecomp hs (s i * 1)).2 = y i
    rw [h1, one_smul]
  mul_smul g₁ g₂ y := by
    ext i
    let p₁ := cosetDecomp hs (s i * g₁)
    let p₂ := cosetDecomp hs (s p₁.2 * g₂)
    have hprod : ((p₁.1 * p₂.1 : H) : G) * s p₂.2 = s i * (g₁ * g₂) := by
      push_cast
      rw [mul_assoc, cosetDecomp_spec hs (s p₁.2 * g₂), ← mul_assoc,
        cosetDecomp_spec hs (s i * g₁), mul_assoc]
    change (cosetDecomp hs (s i * (g₁ * g₂))).1 • y (cosetDecomp hs (s i * (g₁ * g₂))).2 =
      p₁.1 • (p₂.1 • y p₂.2)
    rw [cosetDecomp_eq_of_eq hs hprod, mul_smul]

private lemma coindMulAction_mul_transversal_zero {G : Type*} [Group G] {H : Subgroup G}
    {k : ℕ} (hk : 0 < k) {s : Fin k → G} (hs0 : s ⟨0, hk⟩ = 1)
    (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    {X : Type*} [MulAction H X] (h : H) (i : Fin k) (y : Fin k → X) :
    let _ : MulAction G (Fin k → X) := coindMulAction hs X
    (((h : G) * s i) • y) ⟨0, hk⟩ = h • y i := by
  let _ : MulAction G (Fin k → X) := coindMulAction hs X
  have hd : cosetDecomp hs (s ⟨0, hk⟩ * ((h : G) * s i)) = (h, i) :=
    cosetDecomp_eq_of_eq hs (by rw [hs0, one_mul])
  change (cosetDecomp hs (s ⟨0, hk⟩ * ((h : G) * s i))).1 •
    y (cosetDecomp hs (s ⟨0, hk⟩ * ((h : G) * s i))).2 = h • y i
  rw [hd]

private lemma measurableConstSMul_coind {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    (X : Type*) [MeasurableSpace X] [MulAction H X] [MeasurableConstSMul H X] :
    let _ : MulAction G (Fin k → X) := coindMulAction hs X
    MeasurableConstSMul G (Fin k → X) := by
  let _ : MulAction G (Fin k → X) := coindMulAction hs X
  exact ⟨fun g ↦ Measurable.of_eval fun i ↦
    (measurable_const_smul (cosetDecomp hs (s i * g)).1).comp
      (measurable_pi_apply (cosetDecomp hs (s i * g)).2)⟩

private lemma smulInvariantMeasure_coind {G : Type*} [Group G] {H : Subgroup G} {k : ℕ}
    {s : Fin k → G} (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction H X] [MeasurableConstSMul H X] [SMulInvariantMeasure H X μ] :
    let _ : MulAction G (Fin k → X) := coindMulAction hs X
    SMulInvariantMeasure G (Fin k → X) (Measure.pi fun _ : Fin k ↦ μ) := by
  let _ : MulAction G (Fin k → X) := coindMulAction hs X
  have _ : MeasurableConstSMul G (Fin k → X) := measurableConstSMul_coind hs X
  let ν : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ μ
  have hidx_inv : ∀ (g : G) (i : Fin k),
      (cosetDecomp hs (s (cosetDecomp hs (s i * g)).2 * g⁻¹)).2 = i := fun g i ↦ by
    let p₁ := cosetDecomp hs (s i * g)
    let p₂ := cosetDecomp hs (s p₁.2 * g⁻¹)
    have hprod : ((p₁.1 * p₂.1 : H) : G) * s p₂.2 = s i := by
      push_cast
      rw [mul_assoc, cosetDecomp_spec hs (s p₁.2 * g⁻¹), ← mul_assoc,
        cosetDecomp_spec hs (s i * g), mul_inv_cancel_right]
    have hi_self : (cosetDecomp hs (s i)).2 = i :=
      congrArg Prod.snd (cosetDecomp_eq_of_eq hs (by simp : ((1 : H) : G) * s i = s i))
    exact (congrArg Prod.snd (cosetDecomp_eq_of_eq hs hprod)).symm.trans hi_self
  have hmap : ∀ g : G, ν.map (g • ·) = ν := fun g ↦ by
    symm
    refine Measure.pi_eq fun E hE ↦ ?_
    let σ : Fin k ≃ Fin k :=
      { toFun := fun i ↦ (cosetDecomp hs (s i * g)).2
        invFun := fun j ↦ (cosetDecomp hs (s j * g⁻¹)).2
        left_inv := hidx_inv g
        right_inv := fun j ↦ by simpa using hidx_inv g⁻¹ j }
    let E' : Fin k → Set X := fun j ↦
      ((cosetDecomp hs (s (σ.symm j) * g)).1 • ·) ⁻¹' (E (σ.symm j))
    have hpre : (g • ·) ⁻¹' (Set.univ.pi E) = Set.univ.pi E' := by
      ext y
      have hcoord : ∀ i : Fin k, (g • y) i = (cosetDecomp hs (s i * g)).1 • y (σ i) :=
        fun _ ↦ rfl
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, E', hcoord]
      refine ⟨fun hy j ↦ ?_, fun hy i ↦ ?_⟩
      · have h1 := hy (σ.symm j); rwa [σ.apply_symm_apply j] at h1
      · have h1 := hy (σ i); rwa [σ.symm_apply_apply i] at h1
    rw [Measure.map_apply (measurable_const_smul g) (MeasurableSet.univ_pi hE),
      hpre, Measure.pi_pi]
    calc ∏ j : Fin k, μ (E' j)
      _ = ∏ j : Fin k, μ (E (σ.symm j)) :=
        Finset.prod_congr rfl fun j _ ↦ measure_preimage_smul μ _ (E (σ.symm j))
      _ = ∏ i : Fin k, μ (E i) := σ.symm.prod_comp fun i ↦ μ (E i)
  exact ⟨fun g s hs_meas ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs_meas, hmap g]⟩

/-- An essentially free probability-preserving action of a nontrivial group has no atom of
measure `1`. -/
private lemma measure_singleton_lt_one_of_nontrivial_isEssentiallyFree
    {H X : Type*} [Group H] [Nontrivial H] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction H X] [SMulInvariantMeasure H X μ]
    [MulAction.IsEssentiallyFree H X μ] (x₀ : X) :
    μ {x₀} < 1 := by
  by_contra hge
  have hx1 : μ {x₀} = 1 := le_antisymm prob_le_one (not_lt.mp hge)
  obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
  have hfix : h₀ • x₀ = x₀ := by
    by_contra hne
    have hgx : μ ({h₀ • x₀} : Set X) = 1 := by
      have himg : ({h₀ • x₀} : Set X) = (h₀⁻¹ • ·) ⁻¹' ({x₀} : Set X) := by
        ext y; simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [← h]⟩
      rw [himg, measure_preimage_smul, hx1]
    have hsum : μ ({x₀} ∪ {h₀ • x₀} : Set X) = 2 := by
      rw [measure_union (Set.disjoint_singleton.mpr (Ne.symm hne)) (measurableSet_singleton _),
        hx1, hgx]; norm_num
    have hle1 : μ ({x₀} ∪ {h₀ • x₀} : Set X) ≤ 1 := prob_le_one
    rw [hsum] at hle1; exact absurd hle1 (by norm_num)
  have hsub : ({x₀} : Set X) ⊆ {y : X | MulAction.stabilizer H y = ⊥}ᶜ := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; intro hbot
    have hmem : h₀ ∈ MulAction.stabilizer H y := hfix
    rw [hbot, Subgroup.mem_bot] at hmem; exact hh₀ hmem
  have h1 : μ {y : X | MulAction.stabilizer H y = ⊥}ᶜ = 1 :=
    le_antisymm prob_le_one (hx1 ▸ measure_mono hsub)
  have h0 : μ {y : X | MulAction.stabilizer H y = ⊥}ᶜ = 0 :=
    MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  simp [h0] at h1

/-- Coinduction from an essentially free p.m.p. action of a nontrivial finite-index subgroup `H`
yields an essentially faithful p.m.p. action of `G` on `(Fin k → X, Measure.pi fun _ ↦ μ)`. -/
private lemma isEssentiallyFaithful_coind {G : Type*} [Group G] [Countable G]
    {H : Subgroup G} [Nontrivial H]
    {k : ℕ} (hk : 0 < k) {s : Fin k → G} (hs0 : s ⟨0, hk⟩ = 1)
    (hs : ∀ g : G, ∃! p : H × Fin k, g = (p.1 : G) * s p.2)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction H X] [MeasurableConstSMul H X]
    [SMulInvariantMeasure H X μ] [MulAction.IsEssentiallyFree H X μ] :
    let _ : MulAction G (Fin k → X) := coindMulAction hs X
    IsEssentiallyFaithful G (Fin k → X) (Measure.pi fun _ : Fin k ↦ μ) := by
  let _ : MulAction G (Fin k → X) := coindMulAction hs X
  have _ : MeasurableConstSMul G (Fin k → X) := measurableConstSMul_coind hs X
  let ν : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ μ
  refine ⟨fun g hg ↦ ?_⟩
  have hfix_meas : MeasurableSet (MulAction.fixedBy (Fin k → X) g) :=
    measurableSet_eq_fun (measurable_const_smul g) measurable_id
  suffices hlt1 : ν (MulAction.fixedBy (Fin k → X) g) < 1 by
    have hsum : ν (MulAction.fixedBy (Fin k → X) g) + ν (MulAction.fixedBy (Fin k → X) g)ᶜ = 1 := by
      rw [measure_add_measure_compl hfix_meas, measure_univ]
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), add_zero] at hsum; exact hlt1.ne hsum
  by_cases hperm : ∀ i : Fin k, (cosetDecomp hs (s i * g)).2 = i
  · let i₀ : Fin k := ⟨0, hk⟩
    have hg_eq : ((cosetDecomp hs (s i₀ * g)).1 : G) = g := by
      have hspec := cosetDecomp_spec hs (s i₀ * g)
      rw [hperm i₀] at hspec; simpa [i₀, hs0] using hspec
    have hh_ne : (cosetDecomp hs (s i₀ * g)).1 ≠ 1 := fun h1 ↦
      hg (by rw [← hg_eq, h1, Subgroup.coe_one])
    have hsub : MulAction.fixedBy (Fin k → X) g ⊆
        (Function.eval i₀) ⁻¹' (MulAction.fixedBy X (cosetDecomp hs (s i₀ * g)).1) := by
      intro y hy
      have hact : (g • y) i₀ = (cosetDecomp hs (s i₀ * g)).1 • y i₀ := by
        change (cosetDecomp hs (s i₀ * g)).1 • y (cosetDecomp hs (s i₀ * g)).2 = _
        rw [hperm i₀]
      exact MulAction.mem_fixedBy.mpr (hact ▸ congrFun (MulAction.mem_fixedBy.mp hy) i₀)
    have h0 : ν (MulAction.fixedBy (Fin k → X) g) = 0 := by
      refine measure_mono_null hsub ?_
      have hfixX_meas : MeasurableSet (MulAction.fixedBy X (cosetDecomp hs (s i₀ * g)).1) :=
        measurableSet_eq_fun (measurable_const_smul _) measurable_id
      rw [(measurePreserving_eval (fun _ : Fin k ↦ μ) i₀).measure_preimage
        hfixX_meas.nullMeasurableSet]
      exact (MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mp ‹_›) _ hh_ne
    simp [h0]
  · push Not at hperm
    obtain ⟨i, hi⟩ := hperm
    let j : Fin k := (cosetDecomp hs (s i * g)).2
    let h : H := (cosetDecomp hs (s i * g)).1
    let S : Set (X × X) := {p : X × X | p.1 = h • p.2}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun measurable_fst ((measurable_const_smul h).comp measurable_snd)
    have hsub : MulAction.fixedBy (Fin k → X) g ⊆ (fun y : Fin k → X ↦ (y i, y j)) ⁻¹' S :=
      fun _ hy ↦ (congrFun (MulAction.mem_fixedBy.mp hy) i).symm
    have hmp_pair := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) (Ne.symm hi)
    have hprod_lt : (μ.prod μ) S < 1 := by
      rw [Measure.prod_apply_symm hS_meas]
      have hsec : ∀ x₂ : X, (fun x₁ : X ↦ (x₁, x₂)) ⁻¹' S = {h • x₂} := fun x₂ ↦ by
        ext x₁; simp [S]
      have hmeas_sec : Measurable fun x₂ : X ↦ μ {h • x₂} := by
        have hswap_sec : ∀ x₂ : X, Prod.mk x₂ ⁻¹' (Prod.swap ⁻¹' S) = {h • x₂} := fun x₂ ↦ by
          ext x₁; simp [S]
        simpa only [hswap_sec] using
          measurable_measure_prodMk_left (ν := μ) (measurable_swap hS_meas)
      simp_rw [hsec]
      have hle_one : (∫⁻ x₂ : X, μ {h • x₂} ∂μ) ≤ 1 := by
        simpa using lintegral_mono (μ := μ) fun _ ↦ prob_le_one
      refine lt_of_le_of_ne hle_one fun heq1 ↦ ?_
      have hsub_eq : (∫⁻ x₂ : X, (1 - μ {h • x₂}) ∂μ) = 0 := by
        rw [lintegral_sub hmeas_sec (by rw [heq1]; exact ENNReal.one_ne_top)
          (Eventually.of_forall fun _ ↦ prob_le_one), lintegral_one, measure_univ, heq1, tsub_self]
      have hae1 : ∀ᵐ x₂ ∂μ, μ {h • x₂} = 1 := by
        filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hmeas_sec)).mp hsub_eq] with
          x₂ hx₂
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hx₂)
      obtain ⟨x₂, hx₂⟩ := hae1.exists
      exact (measure_singleton_lt_one_of_nontrivial_isEssentiallyFree (H := H) μ (h • x₂)).ne hx₂
    calc ν (MulAction.fixedBy (Fin k → X) g)
      _ ≤ ν ((fun y : Fin k → X ↦ (y i, y j)) ⁻¹' S) := measure_mono hsub
      _ = (μ.prod μ) S := hmp_pair.measure_preimage hS_meas.nullMeasurableSet
      _ < 1 := hprod_lt

end CoinducedAction

/-! ### Finite-product coordinate `epsEntropy` and Proposition 11 -/

section FiniteIndexClosureProp11

private lemma isEpsEntropyCover_comp_eval {k : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ω : X → X → ℝ} (i : Fin k) {ε : ℝ} {m : ℕ}
    (hcov : IsEpsEntropyCover μ ω ε m) :
    IsEpsEntropyCover (Measure.pi fun _ : Fin k ↦ μ)
      (fun y z : Fin k → X ↦ ω (y i) (z i)) ε m := by
  obtain ⟨hm, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
  have hev_mp := measurePreserving_eval (fun _ : Fin k ↦ μ) i
  let proj : (Fin k → X) → X := fun y ↦ y i
  refine isEpsEntropyCover_iff.mpr ⟨hm, proj ⁻¹' X₀, fun c ↦ proj ⁻¹' P c,
    hev_mp.measurable hX₀, fun c ↦ hev_mp.measurable (hP c), ?_, ?_, fun c ↦ ?_⟩
  · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
  · rwa [hev_mp.measure_preimage hX₀.nullMeasurableSet]
  · exact ((semimetricDiam_comp ω proj (proj ⁻¹' P c)).trans_lt
      ((semimetricDiam_mono (Set.image_preimage_subset proj (P c))).trans_lt (hdiam c)))

/-- Pulling back an admissible semimetric along a coordinate projection of a finite product space
preserves admissibility. -/
private lemma isAdmissibleSemimetric_comp_eval {k : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) (i : Fin k) :
    IsAdmissibleSemimetric (Measure.pi fun _ : Fin k ↦ μ)
      (fun y z : Fin k → X ↦ ω (y i) (z i)) := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨hadm.isMeasurableSemimetric.comp
    (measurePreserving_eval (fun _ : Fin k ↦ μ) i).measurable, fun ε hε ↦ ?_⟩
  obtain ⟨m, hcov⟩ := hadm.exists_isEpsEntropyCover hε
  exact ⟨m, isEpsEntropyCover_comp_eval μ i hcov⟩

/-- `epsEntropy` on `(Fin k → X, Measure.pi fun _ : Fin k ↦ μ)` of a single-coordinate pullback
`(y, z) ↦ ω (y i) (z i)` coincides with `epsEntropy μ ω`. -/
private lemma epsEntropy_pi_fin_eval_eq {k : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ω : X → X → ℝ) (i : Fin k) (ε : ℝ) :
    epsEntropy (Measure.pi fun _ : Fin k ↦ μ) (fun y z : Fin k → X ↦ ω (y i) (z i)) ε =
      epsEntropy μ ω ε := by
  let ν : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ μ
  let ν' : Measure (∀ j : {j : Fin k // j ≠ i}, X) := Measure.pi fun _ ↦ μ
  let e : (Fin k → X) ≃ (X × ∀ j : {j : Fin k // j ≠ i}, X) :=
    Equiv.piSplitAt i (fun _ : Fin k ↦ X)
  have he_mp : MeasurePreserving e ν (μ.prod ν') :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ μ) i
  have he_symm_meas : Measurable e.symm := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      have heq : (fun p : X × ∀ u : {u : Fin k // u ≠ j}, X ↦ e.symm p j) = Prod.fst := by
        ext p; simp [e]
      rw [heq]; exact measurable_fst
    · have heq : (fun p : X × ∀ u : {u : Fin k // u ≠ i}, X ↦ e.symm p j) =
          fun p ↦ p.2 ⟨j, hji⟩ := by
        ext p; simp [e, hji]
      rw [heq]
      exact (measurable_pi_apply (X := fun _ : {u : Fin k // u ≠ i} ↦ X) ⟨j, hji⟩).comp
        measurable_snd
  have he_symm_mp : MeasurePreserving e.symm (μ.prod ν') ν := by
    refine MeasurePreserving.mk he_symm_meas ?_
    rw [← he_mp.map_eq, Measure.map_map he_symm_meas he_mp.measurable]
    have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [hcomp, Measure.map_id]
  have hiff : ∀ m : ℕ,
      IsEpsEntropyCover ν (fun y z : Fin k → X ↦ ω (y i) (z i)) ε m ↔
        IsEpsEntropyCover μ ω ε m := fun m ↦ by
    refine ⟨fun hcov ↦ ?_, isEpsEntropyCover_comp_eval μ i⟩
    obtain ⟨hm, Y₀, P, hY₀, hP, huniv, hμY₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
    have hlint : ∫⁻ w : ∀ j : {j : Fin k // j ≠ i}, X,
        μ ((fun x : X ↦ e.symm (x, w)) ⁻¹' Y₀) ∂ν' = ν Y₀ := by
      rw [← he_symm_mp.measure_preimage hY₀.nullMeasurableSet,
        Measure.prod_apply_symm (he_symm_mp.measurable hY₀)]
      rfl
    have hex_w : ∃ w₀ : ∀ j : {j : Fin k // j ≠ i}, X,
        μ ((fun x : X ↦ e.symm (x, w₀)) ⁻¹' Y₀) < ENNReal.ofReal ε := by
      by_contra hnone; push Not at hnone
      have hconst : ENNReal.ofReal ε = ∫⁻ _, ENNReal.ofReal ε ∂ν' := by simp
      exact hμY₀.not_ge (hconst.trans_le ((lintegral_mono hnone).trans_eq hlint))
    obtain ⟨w₀, hw₀⟩ := hex_w
    let ι : X → (Fin k → X) := fun x ↦ e.symm (x, w₀)
    have hι_meas : Measurable ι :=
      he_symm_mp.measurable.comp (measurable_id.prodMk measurable_const)
    refine isEpsEntropyCover_iff.mpr ⟨hm, ι ⁻¹' Y₀, fun c ↦ ι ⁻¹' P c, hι_meas hY₀,
      fun c ↦ hι_meas (hP c), ?_, hw₀, fun c ↦ ?_⟩
    · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
    · have hcomp_ω : (fun x z : X ↦ ω (ι x i) (ι z i)) = ω := by
        ext x z; simp [ι, e]
      rw [← hcomp_ω]
      exact ((semimetricDiam_comp (fun y z : Fin k → X ↦ ω (y i) (z i)) ι (ι ⁻¹' P c)).trans_lt
        ((semimetricDiam_mono (Set.image_preimage_subset ι (P c))).trans_lt (hdiam c)))
  have hmin : minEpsEntropyCover ν (fun y z : Fin k → X ↦ ω (y i) (z i)) ε =
      minEpsEntropyCover μ ω ε := by
    by_cases hex : ∃ m : ℕ, IsEpsEntropyCover μ ω ε m
    · obtain ⟨m₀, hm₀⟩ := hex
      have hex' : ∃ m : ℕ, IsEpsEntropyCover ν (fun y z : Fin k → X ↦ ω (y i) (z i)) ε m :=
        ⟨m₀, (hiff m₀).mpr hm₀⟩
      exact le_antisymm
        (minEpsEntropyCover_le ((hiff _).mpr (isEpsEntropyCover_minEpsEntropyCover ⟨m₀, hm₀⟩)))
        (minEpsEntropyCover_le ((hiff _).mp (isEpsEntropyCover_minEpsEntropyCover hex')))
    · have hex' : ¬ ∃ m : ℕ, IsEpsEntropyCover ν (fun y z : Fin k → X ↦ ω (y i) (z i)) ε m :=
        fun ⟨m, hm⟩ ↦ hex ⟨m, (hiff m).mp hm⟩
      classical
      simp only [minEpsEntropyCover_def, hex, hex', ↓reduceDIte]
  rw [epsEntropy_def, epsEntropy_def, hmin]

/-- If `epsEntropy μ ω δ = 0` for an admissible semimetric `ω`, then the uniform coordinate
average `ωAvg y₁ y₂ = k⁻¹ * ∑ i, ω (y₁ i) (y₂ i)` on `(Fin k → X, Measure.pi fun _ ↦ μ)` admits a
1-cell `(2 * √δ)`-cover whenever `k * δ < 2 * √δ`. -/
private lemma isEpsEntropyCover_one_coordAvg_of_epsEntropy_eq_zero {k : ℕ} (hk : 0 < k)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ω : X → X → ℝ} (hω_adm : IsAdmissibleSemimetric μ ω) {δ : ℝ} (hδ : 0 < δ)
    (hkδ : (k : ℝ) * δ < 2 * Real.sqrt δ) (hzero : epsEntropy μ ω δ = 0) :
    IsEpsEntropyCover (Measure.pi fun _ : Fin k ↦ μ)
      (fun y₁ y₂ : Fin k → X ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ω (y₁ i) (y₂ i)) (2 * Real.sqrt δ) 1 := by
  have hmin1 : minEpsEntropyCover μ ω δ = 1 := by
    have hpos := minEpsEntropyCover_pos (hω_adm.exists_isEpsEntropyCover hδ)
    by_contra hne1
    have h2m : 2 ≤ minEpsEntropyCover μ ω δ := by omega
    have hpos' : 0 < epsEntropy μ ω δ := by
      rw [epsEntropy_def]
      exact Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) h2m))
    linarith
  obtain ⟨_, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp
    (hmin1 ▸ isEpsEntropyCover_minEpsEntropyCover (hω_adm.exists_isEpsEntropyCover hδ))
  have hU0 : (⋃ j : Fin 1, P j) = P 0 := by ext x; simp
  rw [hU0] at huniv
  let ν : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ μ
  let Y₀ : Set (Fin k → X) := ⋃ i : Fin k, (Function.eval i) ⁻¹' X₀
  let Q₀ : Set (Fin k → X) := ⋂ i : Fin k, (Function.eval i) ⁻¹' (P 0)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine isEpsEntropyCover_iff.mpr ⟨Nat.one_pos, Y₀, fun _ ↦ Q₀,
    MeasurableSet.iUnion fun i ↦ measurable_pi_apply i hX₀,
    fun _ ↦ MeasurableSet.iInter fun i ↦ measurable_pi_apply i (hP 0), ?_, ?_, fun _ ↦ ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    by_cases hyY₀ : y ∈ Y₀
    · exact Or.inl hyY₀
    · refine Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩)
      exact (huniv ▸ Set.mem_univ (y i) : y i ∈ X₀ ∪ P 0).resolve_left fun hm ↦
        hyY₀ (Set.mem_iUnion.mpr ⟨i, hm⟩)
  · have hY₀_eq : Y₀ = ⋃ i ∈ (Finset.univ : Finset (Fin k)), (Function.eval i) ⁻¹' X₀ := by
      simp [Y₀]
    rw [hY₀_eq]
    calc ν (⋃ i ∈ (Finset.univ : Finset (Fin k)), (Function.eval i) ⁻¹' X₀)
      _ ≤ ∑ i : Fin k, ν ((Function.eval i) ⁻¹' X₀) :=
          measure_biUnion_finset_le Finset.univ fun i : Fin k ↦ (Function.eval i) ⁻¹' X₀
      _ = (k : ℝ≥0∞) * μ X₀ := by
          rw [Finset.sum_congr rfl fun i _ ↦
            (measurePreserving_eval (fun _ : Fin k ↦ μ) i).measure_preimage hX₀.nullMeasurableSet]
          simp
      _ < (k : ℝ≥0∞) * ENNReal.ofReal δ :=
          ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k) hμX₀
      _ = ENNReal.ofReal ((k : ℝ) * δ) := by
          simp [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hk_pos.le]
      _ < ENNReal.ofReal (2 * Real.sqrt δ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hkδ
  · refine semimetricDiam_lt_ofReal_of_forall_le (δ := δ) (by positivity)
      (by nlinarith) fun y hy z hz ↦ ?_
    have hle_sum : ∑ i : Fin k, ω (y i) (z i) ≤ (k : ℝ) * δ := by
      calc ∑ i : Fin k, ω (y i) (z i)
        _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ ↦
            (lt_of_semimetricDiam_lt_ofReal (hdiam 0)
              (Set.mem_iInter.mp hy i) (Set.mem_iInter.mp hz i)).le
        _ = (k : ℝ) * δ := by simp
    calc (k : ℝ)⁻¹ * ∑ i : Fin k, ω (y i) (z i)
      _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hk_pos.le)
      _ = δ := inv_mul_cancel_left₀ hk_pos.ne' δ

/-- **Proposition 11** (`main.tex:390-431`): if `H` is a finite-index
subgroup of a countable amenable group `G` and `G` has a scaling entropy growth gap, then `H`
also has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_of_finiteIndex {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) (H : Subgroup G) [H.FiniteIndex]
    (hgap : HasScalingEntropyGapGroup G) :
    HasScalingEntropyGapGroup H := by
  classical
  have _ : Nontrivial H := nontrivial_of_finiteIndex_of_hasScalingEntropyGapGroup H hgap
  obtain ⟨W, hW⟩ := Group.exists_isBiFoelnerSeq hG
  obtain ⟨k, hk, s, hs0, hs⟩ := exists_rightTransversal H
  obtain ⟨_, F, Wtilde, _, hF_fol, hWtilde_fol, hWtilde_eq⟩ :=
    exists_subseq_coset_foelner hk hs hW
  have hWtilde_gap : HasScalingEntropyGap G Wtilde :=
    (hasScalingEntropyGapGroup_iff_of_isFoelnerSeq hWtilde_fol).mp hgap
  obtain ⟨φ, hφ_mono, hφ_tendsto, hφ_bound⟩ :=
    hasScalingEntropyGap_of_isFoelnerSeq_tendsto hWtilde_gap hWtilde_fol
  have hφ_unb : ¬ BddAbove (Set.range φ) := by
    rintro ⟨B, hB⟩
    obtain ⟨m, hm⟩ := (hφ_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hm.not_ge (hB ⟨m, rfl⟩)
  rw [hasScalingEntropyGapGroup_iff]
  refine ⟨F, ?_⟩
  rw [hasScalingEntropyGap_def]
  refine ⟨hF_fol, φ, hφ_unb, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  let Y := Fin k → X
  let _ : MulAction G Y := coindMulAction hs X
  have _ : MeasurableConstSMul G Y := measurableConstSMul_coind hs X
  let ν : Measure Y := Measure.pi fun _ : Fin k ↦ μ
  have _ : SMulInvariantMeasure G Y ν := smulInvariantMeasure_coind hs X μ
  have _ : MeasurableConstSMul G (ℕ → Y) := measurableConstSMul_pi_nat G Y
  have _ : SMulInvariantMeasure G (ℕ → Y) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    smulInvariantMeasure_pi_nat G Y ν
  have _ : MulAction.IsEssentiallyFree G (ℕ → Y) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (isEssentiallyFaithful_coind hk hs0 hs X μ).isEssentiallyFree_pi_nat
  have hlow_G : scalingClassOf (fun m _ ↦ φ m) ≤ scalingEntropy G ν Wtilde := by
    rw [← scalingEntropy_pi_nat_eq ν hWtilde_fol]
    exact hφ_bound (ℕ → Y) (Measure.infinitePi fun _ : ℕ ↦ ν)
  let d : X → X → ℝ := stdBorelMetric X
  let ρtilde : Y → Y → ℝ := fun y₁ y₂ ↦ d (y₁ ⟨0, hk⟩) (y₂ ⟨0, hk⟩)
  have hd_adm : IsAdmissibleSemimetric μ d := isAdmissibleSemimetric_stdBorelMetric μ
  have hρtilde_meas : IsMeasurableSemimetric ρtilde :=
    (isMeasurableSemimetric_stdBorelMetric X).comp
      (measurable_pi_apply (X := fun _ : Fin k ↦ X) ⟨0, hk⟩)
  have hρtilde_sum : IsSummableSemimetric ν ρtilde :=
    hρtilde_meas.isSummableSemimetric_of_le fun _ _ ↦ stdBorelMetric_le_one X _ _
  have hρtilde_adm : IsAdmissibleSemimetric ν ρtilde :=
    isAdmissibleSemimetric_comp_eval μ hd_adm ⟨0, hk⟩
  have hρtilde_gen : IsGeneratingSemimetric G ν ρtilde := by
    rw [isGeneratingSemimetric_iff]
    refine ⟨hρtilde_meas, Set.univ, MeasurableSet.univ, by simp, fun y₁ _ y₂ _ hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hsi : ∀ y : Y, (s i • y) ⟨0, hk⟩ = y i := fun y ↦ by
      simpa using coindMulAction_mul_transversal_zero hk hs0 hs (1 : H) i y
    exact ⟨s i, by simpa only [ρtilde, hsi] using stdBorelMetric_pos_iff.mpr hi⟩
  rw [scalingEntropy_eq_scalingClassOf ν hWtilde_fol hρtilde_sum hρtilde_adm hρtilde_gen] at hlow_G
  rw [scalingEntropy_def]
  rw [scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hlow_G ⊢
  obtain ⟨δ', hδ', C, hC, hev_G⟩ := by simpa only [seqDominates_iff] using hlow_G 1 zero_lt_one
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_G
  intro ε hε
  let δ₀ : ℝ := min (min (ε / 2) (δ' / 2)) (1 / (2 * (k : ℝ)))
  let δ : ℝ := δ₀ ^ 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ0 : 0 < δ₀ := by positivity
  have hδ0_le_half : δ₀ ≤ 1 / 2 :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le zero_lt_two (by linarith))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by nlinarith
  have h2sqrt_le_δ' : 2 * Real.sqrt δ ≤ δ' := by
    rw [Real.sqrt_sq hδ0.le]
    have h1 : δ₀ ≤ δ' / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hkδ_lt_2sqrt : (k : ℝ) * δ < 2 * Real.sqrt δ := by
    rw [Real.sqrt_sq hδ0.le]
    have h1 : (k : ℝ) * δ₀ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
    have h2 : (k : ℝ) * δ ≤ (1 / 2 : ℝ) * δ₀ := by
      calc (k : ℝ) * δ = ((k : ℝ) * δ₀) * δ₀ := by dsimp only [δ]; ring
        _ ≤ (1 / 2 : ℝ) * δ₀ := mul_le_mul_of_nonneg_right h1 hδ0.le
    linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hφ_tendsto.eventually (eventually_gt_atTop 0))
  refine ⟨δ, hδ, seqDominates_iff.mpr
    ⟨2 * C * (k : ℝ), by positivity, eventually_atTop.mpr ⟨max M₀ M₁, fun m hm ↦ ?_⟩⟩⟩
  have hm₀ : M₀ ≤ m := (le_max_left M₀ M₁).trans hm
  have hm₁ : M₁ ≤ m := (le_max_right M₀ M₁).trans hm
  let ωm : X → X → ℝ := groupAvgSemimetric (F m) d
  have hωm_adm : IsAdmissibleSemimetric μ ωm := hd_adm.groupAvgSemimetric (F m)
  let σ : Fin k → Y → Y → ℝ := fun i y₁ y₂ ↦ ωm (y₁ i) (y₂ i)
  have hσ_adm : ∀ i : Fin k, IsAdmissibleSemimetric ν (σ i) := fun i ↦
    isAdmissibleSemimetric_comp_eval μ hωm_adm i
  have hσ_le : ∀ i : Fin k, ∀ᵐ p ∂(ν.prod ν), σ i p.1 p.2 ≤ 1 := fun _ ↦
    Eventually.of_forall fun _ ↦ groupAvgSemimetric_le_one (F m) (stdBorelMetric_le_one X) _ _
  have havg_eq : groupAvgSemimetric (Wtilde m) ρtilde =
      fun y₁ y₂ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, σ i y₁ y₂ := by
    ext y₁ y₂
    have hinj : Set.InjOn (fun p : H × Fin k ↦ (p.1 : G) * s p.2)
        ↑(F m ×ˢ (Finset.univ : Finset (Fin k))) := fun p₁ _ p₂ _ heq ↦
      (cosetDecomp_eq_of_eq hs heq).symm.trans (cosetDecomp_eq_of_eq hs rfl)
    have hcard_Wtilde : #(Wtilde m) = #(F m) * k := by
      rw [hWtilde_eq m, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
        Fintype.card_fin]
    have hsum_Wtilde : ∑ g ∈ Wtilde m, ρtilde (g • y₁) (g • y₂) =
        ∑ i : Fin k, ∑ h ∈ F m, d (h • y₁ i) (h • y₂ i) := by
      rw [hWtilde_eq m, Finset.sum_image hinj, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [ρtilde]
      rw [coindMulAction_mul_transversal_zero hk hs0 hs h i y₁,
        coindMulAction_mul_transversal_zero hk hs0 hs h i y₂]
    have hFm_pos : (0 : ℝ) < #(F m) := Nat.cast_pos.mpr (hF_fol.1 m).card_pos
    simp only [groupAvgSemimetric_def, hcard_Wtilde, Nat.cast_mul, hsum_Wtilde, ωm, σ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    field_simp [hFm_pos.ne', hk_pos.ne']
  have hent_i : ∀ i : Fin k, epsEntropy ν (σ i) δ = epsEntropy μ ωm δ := fun i ↦
    epsEntropy_pi_fin_eval_eq μ ωm i δ
  have hanti_G := scalingEntropyFun_anti_eps Wtilde hρtilde_adm m (by positivity) h2sqrt_le_δ'
  have hφ_le := hM₀ m hm₀
  simp only [scalingEntropyFun_apply] at hanti_G hφ_le ⊢
  have hωm_pos : 0 < epsEntropy μ ωm δ := by
    by_contra hle0
    have hcov_one : IsEpsEntropyCover ν (groupAvgSemimetric (Wtilde m) ρtilde)
        (2 * Real.sqrt δ) 1 := by
      rw [havg_eq]
      exact isEpsEntropyCover_one_coordAvg_of_epsEntropy_eq_zero hk μ hωm_adm hδ hkδ_lt_2sqrt
        (le_antisymm (not_lt.mp hle0) (epsEntropy_nonneg μ ωm δ))
    have hmin_avg : minEpsEntropyCover ν (groupAvgSemimetric (Wtilde m) ρtilde)
        (2 * Real.sqrt δ) = 1 :=
      Nat.le_antisymm (minEpsEntropyCover_le hcov_one) (minEpsEntropyCover_pos ⟨1, hcov_one⟩)
    have hent0 : epsEntropy ν (groupAvgSemimetric (Wtilde m) ρtilde) (2 * Real.sqrt δ) = 0 := by
      rw [epsEntropy_def, hmin_avg, Nat.cast_one, Real.logb_one]
    have hφ_nonpos : φ m ≤ 0 := (hφ_le.trans (mul_le_mul_of_nonneg_left hanti_G hC.le)).trans_eq
      (by rw [hent0, mul_zero])
    linarith [hM₁ m hm₁]
  have hpz := epsEntropy_two_mul_sqrt_avg_le_two_mul_sum ν hk σ hσ_adm hσ_le ⟨hδ, hδ1⟩
    fun i ↦ (hent_i i).symm ▸ hωm_pos
  rw [← havg_eq] at hpz
  have hsum_eq : 2 * ∑ i : Fin k, epsEntropy ν (σ i) δ = 2 * (k : ℝ) * epsEntropy μ ωm δ := by
    simp [hent_i]; ring
  calc φ m ≤ C * epsEntropy ν (groupAvgSemimetric (Wtilde m) ρtilde) δ' := hφ_le
    _ ≤ C * epsEntropy ν (groupAvgSemimetric (Wtilde m) ρtilde) (2 * Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left hanti_G hC.le
    _ ≤ C * (2 * (k : ℝ) * epsEntropy μ ωm δ) :=
      mul_le_mul_of_nonneg_left (hpz.trans_eq hsum_eq) hC.le
    _ = (2 * C * (k : ℝ)) * epsEntropy μ ωm δ := by ring

end FiniteIndexClosureProp11

end Papers.arxiv_2311_17580
