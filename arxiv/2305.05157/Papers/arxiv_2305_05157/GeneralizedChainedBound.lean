module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ChainedBound

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Generalized Covering Radius Upper Bound for Chained Codes

This module formalizes the parity-check rank characterization of generalized Hamming weights,
invariance of generalized Hamming weights under scalar field extension, and the main generalized
covering radius upper bound $R_t(C) \le \mu_t(C)$ for chained codes (Section 3.1 of Langton and
Raviv, `arXiv:2305.05157v1`).

## Main declarations

* `Papers.«arxiv-2305.05157».generalizedHammingWeight_eq_sInf_parityCheck`: parity-check rank
  characterization $d_r(C) = \min \{|I| : |I| - \mathrm{rank}(H_I) \ge r\}$ (Definition 7).
* `Papers.«arxiv-2305.05157».generalizedHammingWeight_extensionCode`: invariance
  $d_r(C_t) = d_r(C)$ under scalar field extension (Lemma 2).
* `Papers.«arxiv-2305.05157».ghwCoveringBound`,
  `Papers.«arxiv-2305.05157».generalizedCoveringRadius_le_ghwCoveringBound`:
  $R_t(C) \le \mu_t(C) = n - \sum_{r=1}^k \lceil (d_r(C) - d_{r-1}(C)) / q^t \rceil$ (Theorem 6).

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 3.1):
  * Definition 7: `generalizedHammingWeight_eq_sInf_parityCheck`.
  * `\label{lemma:GHWscoincide}`: `generalizedHammingWeight_extensionCode`.
  * `\label{theorem:bound}`: `ghwCoveringBound`, `generalizedCoveringRadius_le_ghwCoveringBound`.
-/

@[expose] public section

open Finset Function Matrix Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section ParityCheckAndExtension

variable {F ι : Type*} [Field F]

/-- **Parity-check characterization of generalized Hamming weights (Definition 7)**: for any
parity-check matrix $H$ of $C$,
$$d_r(C) = \min \{ \lvert I \rvert :
  I \subseteq \iota,\, \lvert I \rvert - \mathrm{rank}(H_I) \ge r \}.$$ -/
theorem generalizedHammingWeight_eq_sInf_parityCheck [Fintype ι] {ρ : Type*} [Finite ρ]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    {r : ℕ} (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r =
      sInf {s : ℕ | ∃ I : Finset ι, I.card = s ∧
        r ≤ I.card - (H.submatrix id (Subtype.val : I → ι)).rank} := by
  classical
  let _ := Fintype.ofFinite ρ
  have hshort_rank : ∀ I : Finset ι,
      Module.finrank F (shorten C (I : Set ι)) =
        I.card - (H.submatrix id (Subtype.val : I → ι)).rank := by
    intro I
    let HI : Matrix ρ I F := H.submatrix id (Subtype.val : I → ι)
    have hker : shorten C (I : Set ι) = LinearMap.ker HI.mulVecLin := by
      ext y
      rw [LinearCode.isParityCheckMatrix_def] at hH
      rw [mem_shorten_iff_extend_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← hH, Matrix.mem_checkedBy_iff]
      simp only [funext_iff, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply]
      refine forall_congr' fun row ↦ ?_
      have hsum : (∑ j ∈ I, H row j * Subtype.val.extend y 0 j) =
          ∑ j : I, H row j.1 * y j := by
        rw [← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Subtype.val_injective.extend_apply y 0 j]
      have hzero_out : ∀ j ∈ Finset.univ \ I, H row j * Subtype.val.extend y 0 j = 0 := by
        intro j hj
        have hjI : j ∉ (I : Set ι) := by
          simpa using (Finset.mem_sdiff.mp hj).2
        rw [Function.extend_val_apply' hjI, Pi.zero_apply, mul_zero]
      rw [← Finset.sum_sdiff (Finset.subset_univ I),
        Finset.sum_eq_zero hzero_out, zero_add, hsum]
      simp [HI]
    rw [hker]
    have hrn := HI.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    dsimp [HI] at hrn
    exact Nat.eq_sub_of_add_eq' hrn
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · refine ⟨Fintype.card ι, Finset.univ, Finset.card_univ, ?_⟩
      rw [← hshort_rank]
      have hequiv : C ≃ₗ[F] shorten C ((Finset.univ : Finset ι) : Set ι) :=
        LinearEquiv.ofBijective
          { toFun := fun c ↦ ⟨fun i ↦ (c : ι → F) i.1,
              mem_shorten.mpr ⟨c, c.2, fun j hj ↦ absurd (Finset.mem_univ j) hj, fun _ ↦ rfl⟩⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          ⟨fun a b hab ↦ Subtype.ext (funext fun j ↦
              congrFun (congrArg Subtype.val hab) ⟨j, Finset.mem_univ j⟩),
           fun y ↦ by
             obtain ⟨u, huC, _, huy⟩ := mem_shorten.mp y.2
             exact ⟨⟨u, huC⟩, Subtype.ext (funext fun j ↦ huy j)⟩⟩
      rw [← hequiv.finrank_eq]
      exact hr
    · rintro s ⟨I, rfl, hrI⟩
      rw [← hshort_rank] at hrI
      obtain ⟨D, hDC, hdim, hDI⟩ := exists_subcode_finrank_eq_and_subcodeSupport_subset C hrI
      calc
        generalizedHammingWeight C r ≤ (subcodeSupport D).ncard :=
          generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim
        _ ≤ (I : Set ι).ncard := Set.ncard_le_ncard hDI
        _ = I.card := Set.ncard_coe_finset I
  · obtain ⟨D₀, hD₀C, hdim₀, hsupp₀⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
    rw [generalizedHammingWeight_def]
    refine le_csInf ⟨(subcodeSupport D₀).ncard, D₀, hD₀C, hdim₀, rfl⟩ ?_
    rintro w ⟨D, hDC, hdim, rfl⟩
    have hs_le : (subcodeSupport D).ncard ≤ Fintype.card ι := ncard_subcodeSupport_le_card D
    obtain ⟨S, hScard, hrS⟩ :=
      (generalizedHammingWeight_le_iff_exists_shorten hr hs_le).mp
        (generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim)
    refine Nat.sInf_le ⟨S.toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card' S, hScard]
    · have hcoe : ((S.toFinset : Finset ι) : Set ι) = S := Set.coe_toFinset S
      rw [← hshort_rank, hcoe]
      exact hrS

private theorem embed_linearIndependent (E : Type*) [Field E] [Algebra F E]
    {m : ℕ} (v : Fin m → ι → F) (hv : LinearIndependent F v) :
    LinearIndependent E (fun j : Fin m ↦ fun i : ι ↦ algebraMap F E (v j i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j₀
  let bE := Module.Free.chooseBasis F E
  have hcoeff : ∀ k : Module.Free.ChooseBasisIndex F E,
      ∑ j : Fin m, bE.repr (g j) k • v j = 0 := by
    intro k
    ext i
    have hgi : ∑ j : Fin m, g j * algebraMap F E (v j i) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg i
    have hsum : ∑ j : Fin m, bE.repr (g j) k * v j i = 0 := by
      calc
        ∑ j : Fin m, bE.repr (g j) k * v j i
            = ∑ j : Fin m, bE.coord k (g j * algebraMap F E (v j i)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hsmul : g j * algebraMap F E (v j i) = v j i • g j := by
                  rw [Algebra.smul_def, mul_comm]
                rw [hsmul, map_smul, smul_eq_mul, mul_comm, bE.coord_apply]
        _ = bE.coord k (∑ j : Fin m, g j * algebraMap F E (v j i)) := by
                rw [map_sum]
        _ = 0 := by
                rw [hgi, map_zero]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum
  exact bE.repr.injective (Finsupp.ext fun k ↦
    (Fintype.linearIndependent_iff.mp hv (fun j ↦ bE.repr (g j) k) (hcoeff k) j₀).trans
      (by simp))

/-- **Invariance of generalized Hamming weights under scalar field extension (Lemma 2)**:
for any field extension $E / F$ and any linear code $C \le (\iota \to F)$, the scalar-extended
code $C_E = \mathrm{extensionCode}\, E\, C \le (\iota \to E)$ has the exact same generalized
Hamming weights: $d_r(C_E) = d_r(C)$ for all $r \in \mathbb{N}$. -/
theorem generalizedHammingWeight_extensionCode [Finite ι] (E : Type*) [Field E] [Algebra F E]
    (C : LinearCode F ι) (r : ℕ) :
    generalizedHammingWeight (extensionCode E C) r = generalizedHammingWeight C r := by
  classical
  let _ := Fintype.ofFinite ι
  let embed : (ι → F) → (ι → E) := fun c i ↦ algebraMap F E (c i)
  have h_span_embed_finrank : ∀ {D : LinearCode F ι} {m : ℕ} (hdim : Module.finrank F D = m),
      Module.finrank E (Submodule.span E (embed '' (D : Set (ι → F)))) = m := by
    intro D m hdim
    let bD := Module.finBasisOfFinrankEq F D hdim
    have hli_DE : LinearIndependent E (fun j : Fin m ↦ embed (bD j : ι → F)) :=
      embed_linearIndependent E (fun j : Fin m ↦ (bD j : ι → F))
        (bD.linearIndependent.map' D.subtype D.ker_subtype)
    have hspan_DE : Submodule.span E (Set.range fun j : Fin m ↦ embed (bD j : ι → F)) =
        Submodule.span E (embed '' (D : Set (ι → F))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(bD j : ι → F), (bD j).2, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨d, hdD, rfl⟩
        have hd_sum : d = ∑ j : Fin m, bD.repr ⟨d, hdD⟩ j • (bD j : ι → F) := by
          have h := congrArg Subtype.val (bD.sum_repr ⟨d, hdD⟩)
          rw [Submodule.coe_sum] at h
          exact h.symm
        have hembed_sum : embed d =
            ∑ j : Fin m, algebraMap F E (bD.repr ⟨d, hdD⟩ j) • embed (bD j : ι → F) := by
          ext i
          conv_lhs => rw [hd_sum]
          simp [embed, Finset.sum_apply, Algebra.smul_def, map_sum, map_mul]
        rw [hembed_sum]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hspan_DE, finrank_span_eq_card hli_DE, Fintype.card_fin]
  have hCE_dim : Module.finrank E (extensionCode E C) = Module.finrank F C :=
    h_span_embed_finrank rfl
  apply le_antisymm
  · rcases lt_or_ge (Module.finrank F C) r with hr_gt | hr_le
    · have hemp : {w : ℕ | ∃ D : LinearCode E ι,
          D ≤ extensionCode E C ∧ Module.finrank E D = r ∧ (subcodeSupport D).ncard = w} = ∅ := by
        refine Set.ext fun w ↦ ?_
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨D, hDC, hdim, _⟩
        have := Submodule.finrank_mono hDC
        omega
      rw [generalizedHammingWeight_def, hemp, Nat.sInf_empty]
      exact Nat.zero_le _
    · obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr_le
      let DE : LinearCode E ι := Submodule.span E (embed '' (D : Set (ι → F)))
      have hDE_le : DE ≤ extensionCode E C := Submodule.span_mono (Set.image_mono hDC)
      have hDE_dim : Module.finrank E DE = r := h_span_embed_finrank hdim
      have hDE_supp : subcodeSupport DE = subcodeSupport D := by
        apply le_antisymm
        · intro i hi
          rcases mem_subcodeSupport.mp hi with ⟨u, huDE, hui⟩
          induction huDE using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨d, hdD, rfl⟩
            exact mem_subcodeSupport.mpr ⟨d, hdD, by simpa [embed] using hui⟩
          | zero => simp at hui
          | add x y _ _ ihx ihy =>
            by_cases hxi : x i = 0
            · exact ihy fun hyi ↦ hui (by simp [hxi, hyi])
            · exact ihx hxi
          | smul a x _ ihx =>
            exact ihx (right_ne_zero_of_mul hui)
        · intro i hi
          rcases mem_subcodeSupport.mp hi with ⟨d, hdD, hdi⟩
          exact mem_subcodeSupport.mpr
            ⟨embed d, Submodule.subset_span ⟨d, hdD, rfl⟩, by simpa [embed] using hdi⟩
      rw [← hsupp, ← hDE_supp]
      exact generalizedHammingWeight_le_ncard_subcodeSupport hDE_le hDE_dim
  · rcases lt_or_ge (Module.finrank F C) r with hr_gt | hr_le
    · have hemp : {w : ℕ | ∃ D : LinearCode F ι,
          D ≤ C ∧ Module.finrank F D = r ∧ (subcodeSupport D).ncard = w} = ∅ := by
        refine Set.ext fun w ↦ ?_
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨D, hDC, hdim, _⟩
        have hDE_dim := h_span_embed_finrank hdim
        have hmono := Submodule.finrank_mono
          (Submodule.span_mono (Set.image_mono hDC) :
            Submodule.span E (embed '' (D : Set (ι → F))) ≤ extensionCode E C)
        rw [hDE_dim, ← extensionCode_def, hCE_dim] at hmono
        omega
      rw [generalizedHammingWeight_def, hemp, Nat.sInf_empty]
      exact Nat.zero_le _
    · have hr_le' : r ≤ Module.finrank E (extensionCode E C) := by
        rw [hCE_dim]; exact hr_le
      obtain ⟨U, hUC, hdimU, hsuppU⟩ :=
        exists_subcode_ncard_subcodeSupport_eq (extensionCode E C) hr_le'
      let bE := Module.Free.chooseBasis F E
      let coordCode : Module.Free.ChooseBasisIndex F E → (ι → E) → (ι → F) :=
        fun k u i ↦ bE.repr (u i) k
      have hcoord_mem : ∀ {u : ι → E}, u ∈ extensionCode E C →
          ∀ k : Module.Free.ChooseBasisIndex F E, coordCode k u ∈ C := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          intro k
          rcases hx with ⟨c', hcC, rfl⟩
          have hvec : coordCode k (embed c') = bE.repr 1 k • c' := by
            ext i
            have hsmul : embed c' i = c' i • (1 : E) := by simp [embed, Algebra.smul_def]
            simp [coordCode, hsmul, mul_comm]
          rw [hvec]
          exact C.smul_mem _ hcC
        | zero =>
          intro k
          convert C.zero_mem using 1
          ext i
          simp [coordCode]
        | add x y _ _ hx hy =>
          intro k
          convert C.add_mem (hx k) (hy k) using 1
          ext i
          simp [coordCode]
        | smul a x _ hx =>
          intro k
          let S : Finset (Module.Free.ChooseBasisIndex F E) :=
            Finset.univ.biUnion fun i : ι ↦ (bE.repr (x i)).support
          have hvec : coordCode k (a • x) =
              ∑ l ∈ S, bE.repr (a * bE l) k • coordCode l x := by
            ext i
            simp only [coordCode, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm a (x i)]
            have hsub : (bE.repr (x i)).support ⊆ S :=
              Finset.subset_biUnion_of_mem (fun m : ι ↦ (bE.repr (x m)).support)
                (Finset.mem_univ i)
            have hx_repr : x i = ∑ l ∈ S, bE.repr (x i) l • bE l :=
              (Module.Basis.linearCombination_repr bE (x i)).symm.trans
                (Finsupp.sum_of_support_subset (bE.repr (x i)) hsub (fun l c ↦ c • bE l)
                  (fun _ _ ↦ zero_smul F _))
            conv_lhs => rw [hx_repr]
            rw [Finset.sum_mul, map_sum]
            induction S using Finset.induction_on with
            | empty => simp
            | @insert l s hl ih =>
              rw [Finset.sum_insert hl, Finset.sum_insert hl, Finsupp.add_apply, ih]
              congr 1
              rw [smul_mul_assoc, mul_comm (bE l) a, map_smul, Finsupp.smul_apply, smul_eq_mul,
                mul_comm]
          rw [hvec]
          exact Submodule.sum_mem _ fun l _ ↦ C.smul_mem _ (hx l)
      let W : LinearCode F ι :=
        Submodule.span F {w : ι → F | ∃ (u : U) (k : Module.Free.ChooseBasisIndex F E),
          coordCode k (u : ι → E) = w}
      have hWC : W ≤ C := by
        rw [Submodule.span_le]
        rintro _ ⟨u, k, rfl⟩
        exact hcoord_mem (hUC u.2) k
      have hW_supp : subcodeSupport W ⊆ subcodeSupport U := by
        intro i hi
        rcases mem_subcodeSupport.mp hi with ⟨w, hwW, hwi⟩
        induction hwW using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨u, k, rfl⟩
          refine mem_subcodeSupport.mpr ⟨u, u.2, fun hui ↦ hwi ?_⟩
          simp [coordCode, hui]
        | zero => simp at hwi
        | add x y _ _ ihx ihy =>
          by_cases hxi : x i = 0
          · exact ihy fun hyi ↦ hwi (by simp [hxi, hyi])
          · exact ihx hxi
        | smul a x _ ihx =>
          exact ihx (right_ne_zero_of_mul hwi)
      have hr_le_W : r ≤ Module.finrank F W := by
        by_contra hlt
        push Not at hlt
        set dW := Module.finrank F W
        let bW := Module.finBasisOfFinrankEq F W rfl
        let WE : LinearCode E ι := Submodule.span E (embed '' (W : Set (ι → F)))
        have hU_le_WE : U ≤ WE := by
          intro u huU
          let S : Finset (Module.Free.ChooseBasisIndex F E) :=
            Finset.univ.biUnion fun i : ι ↦ (bE.repr (u i)).support
          have hu_eq : u = ∑ k ∈ S, bE k • embed (coordCode k u) := by
            ext i
            simp only [embed, coordCode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hsub : (bE.repr (u i)).support ⊆ S :=
              Finset.subset_biUnion_of_mem (fun m : ι ↦ (bE.repr (u m)).support)
                (Finset.mem_univ i)
            have hu_repr : u i = ∑ k ∈ S, bE.repr (u i) k • bE k :=
              (Module.Basis.linearCombination_repr bE (u i)).symm.trans
                (Finsupp.sum_of_support_subset (bE.repr (u i)) hsub (fun l c ↦ c • bE l)
                  (fun _ _ ↦ zero_smul F _))
            conv_lhs => rw [hu_repr]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, mul_comm]
          rw [hu_eq]
          refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          refine ⟨coordCode k u, Submodule.subset_span ⟨⟨u, huU⟩, k, rfl⟩, rfl⟩
        have hWE_le : WE ≤ Submodule.span E (Set.range fun j : Fin dW ↦ embed (bW j : ι → F)) := by
          rw [Submodule.span_le]
          rintro _ ⟨w, hwW, rfl⟩
          have hw_sum : w = ∑ j : Fin dW, bW.repr ⟨w, hwW⟩ j • (bW j : ι → F) := by
            have h := congrArg Subtype.val (bW.sum_repr ⟨w, hwW⟩)
            rw [Submodule.coe_sum] at h
            exact h.symm
          have hembed_sum : embed w =
              ∑ j : Fin dW, algebraMap F E (bW.repr ⟨w, hwW⟩ j) • embed (bW j : ι → F) := by
            ext i
            conv_lhs => rw [hw_sum]
            simp [embed, Finset.sum_apply, Algebra.smul_def, map_sum, map_mul]
          rw [hembed_sum]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hdim_le : Module.finrank E U ≤ dW := by
          calc
            Module.finrank E U ≤ Module.finrank E WE := Submodule.finrank_mono hU_le_WE
            _ ≤ Module.finrank E
                  (Submodule.span E (Set.range fun j : Fin dW ↦ embed (bW j : ι → F))) :=
              Submodule.finrank_mono hWE_le
            _ ≤ (Set.range fun j : Fin dW ↦ embed (bW j : ι → F)).ncard :=
              finrank_span_le_ncard _ (Set.toFinite _)
            _ = ((fun j : Fin dW ↦ embed (bW j : ι → F)) '' Set.univ).ncard := by
              rw [Set.image_univ]
            _ ≤ (Set.univ : Set (Fin dW)).ncard := Set.ncard_image_le (Set.toFinite _)
            _ = dW := by simp
        omega
      obtain ⟨D, hDW, hdimD⟩ := exists_subcode_finrank_eq W hr_le_W
      have hD_supp : (subcodeSupport D).ncard ≤ (subcodeSupport U).ncard :=
        Set.ncard_le_ncard ((subcodeSupport_mono hDW).trans hW_supp)
      rw [← hsuppU]
      exact (generalizedHammingWeight_le_ncard_subcodeSupport (hDW.trans hWC) hdimD).trans hD_supp

end ParityCheckAndExtension

section GeneralizedCoveringBound

variable {F ι : Type*} [Field F]

/-- The generalized Hamming weight upper bound $\mu_t(C)$ on $R_t(C)$ for a linear code
$C \le (\iota \to F)$ over a field of cardinality $q$:
$$\mu_t(C) = n - \sum_{r=1}^k \Bigl\lceil \frac{d_r(C) - d_{r-1}(C)}{q^t} \Bigr\rceil.$$ -/
noncomputable def ghwCoveringBound [Fintype ι] (q t : ℕ) (C : LinearCode F ι) : ℕ :=
  Fintype.card ι -
    ∑ r ∈ Finset.Icc 1 (Module.finrank F C),
      Nat.ceil (((generalizedHammingWeight C r - generalizedHammingWeight C (r - 1) : ℕ) : ℚ) /
        ((q ^ t : ℕ) : ℚ))

/-- Defining formula for `ghwCoveringBound`. -/
theorem ghwCoveringBound_def [Fintype ι] (q t : ℕ) (C : LinearCode F ι) :
    ghwCoveringBound q t C =
      Fintype.card ι -
        ∑ r ∈ Finset.Icc 1 (Module.finrank F C),
          Nat.ceil (((generalizedHammingWeight C r - generalizedHammingWeight C (r - 1) : ℕ) : ℚ) /
            ((q ^ t : ℕ) : ℚ)) :=
  rfl

universe u in
private theorem exists_finField_extension_finrank_eq {K : Type u} [Field K] [Finite K]
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra K E),
      Module.finrank K E = t := by
  let _ := Fintype.ofFinite K
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hqt : 1 < q ^ t := Nat.one_lt_pow (by omega) hq
  let p := ringChar K
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let g_poly : K[X] := X ^ (q ^ t) - X
  let E := g_poly.SplittingField
  let _ : Fintype E := Fintype.ofFinite E
  have hg_ne : g_poly ≠ 0 := X_pow_sub_X_ne_zero hqt
  have hdeg : g_poly.natDegree = q ^ t := natDegree_X_pow_sub_X hqt
  obtain ⟨m, _, hcard⟩ := FiniteField.card K p
  have hq_eq : q = p ^ (m : ℕ) := hcard
  have hp_dvd : p ∣ q ^ t := by
    rw [hq_eq, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero m.2.ne' (by omega))
  have hsep : g_poly.Separable := galois_poly_separable p (q ^ t) hp_dvd
  have hcard_roots : Fintype.card (g_poly.rootSet E) = q ^ t := by
    rw [card_rootSet_eq_natDegree hsep (SplittingField.splits g_poly), hdeg]
  have huniv : g_poly.rootSet E = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    suffices ∀ x ∈ (⊤ : Subalgebra K E), x ∈ g_poly.rootSet E by simpa
    rw [← SplittingField.adjoin_rootSet]
    simp_rw [Algebra.mem_adjoin_iff]
    intro x hx
    have _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have hadd_frob : ∀ (a b : E) (n : ℕ), (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := by
      intro a b n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul a (p ^ n) p, ← pow_mul b (p ^ n) p]
    have hneg_frob : ∀ (a : E) (n : ℕ), (-a) ^ (p ^ n) = -(a ^ (p ^ n)) := by
      intro a n
      rcases hp_prime.1.eq_two_or_odd' with hp2 | hp_odd
      · have _ : CharP E 2 := hp2 ▸ ‹CharP E p›
        rw [CharTwo.neg_eq a, CharTwo.neg_eq (a ^ (p ^ n))]
      · exact (hp_odd.pow).neg_pow a
    refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
      <;> simp_rw [mem_rootSet_of_ne hg_ne]
    · rintro y (⟨r, rfl⟩ | hy)
      · have hr_pow : ∀ n : ℕ, r ^ (q ^ n) = r := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, pow_mul, ih, show r ^ q = r from FiniteField.pow_card r]
        have haeval : aeval (algebraMap K E r) g_poly =
            algebraMap K E (r ^ (q ^ t) - r) := by
          simp [g_poly]
        rw [haeval, hr_pow t, sub_self, map_zero]
      · exact (mem_rootSet_of_ne hg_ne).mp hy
    · simp [g_poly, zero_pow (by omega : q ^ t ≠ 0)]
    · simp [g_poly]
    · intro a b _ _ ha hb
      simp only [g_poly, aeval_sub, aeval_X_pow, aeval_X, sub_eq_zero] at ha hb ⊢
      rw [hq_eq, ← pow_mul, hadd_frob, pow_mul, ← hq_eq, ha, hb]
    · intro a _ ha
      simp only [g_poly, aeval_sub, aeval_X_pow, aeval_X, sub_eq_zero] at ha ⊢
      rw [hq_eq, ← pow_mul, hneg_frob, pow_mul, ← hq_eq, ha]
    · intro a b _ _ ha hb
      simp only [g_poly, aeval_sub, aeval_X_pow, aeval_X, sub_eq_zero] at ha hb ⊢
      rw [mul_pow, ha, hb]
  have hcardE : Fintype.card E = q ^ t := by
    have h1 : (g_poly.rootSet E).ncard = q ^ t := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard_roots]
    rwa [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  have hfinrank : Module.finrank K E = t := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E)] at hcardE
    exact Nat.pow_right_injective hq hcardE
  exact ⟨E, inferInstance, inferInstance, inferInstance, hfinrank⟩

/-- **Generalized covering radius upper bound for chained codes (Theorem 6)**:
for any $[n, k]_q$ chained code $C$ and any $t \ge 1$,
$$R_t(C) \le \mu_t(C) = n - \sum_{r=1}^k
  \Bigl\lceil \frac{d_r(C) - d_{r-1}(C)}{q^t} \Bigr\rceil.$$ -/
theorem generalizedCoveringRadius_le_ghwCoveringBound [Fintype ι] [Fintype F]
    {C : LinearCode F ι} (hC : IsChainedCode C) {t : ℕ} (ht : 1 ≤ t) :
    generalizedCoveringRadius C t ≤ ghwCoveringBound (Fintype.card F) t C := by
  classical
  obtain ⟨E, instFieldE, instFintypeE, instAlgFE, hfinrank⟩ :=
    exists_finField_extension_finrank_eq (K := F) ht
  let _ := instFieldE
  let _ := instFintypeE
  let _ := instAlgFE
  let CE := extensionCode E C
  let embed : (ι → F) → (ι → E) := fun x i ↦ algebraMap F E (x i)
  have hCE_dim : Module.finrank E CE = Module.finrank F C := by
    let bC := Module.finBasis F C
    have hli_E :
        LinearIndependent E (fun j : Fin (Module.finrank F C) ↦ embed (bC j : ι → F)) :=
      embed_linearIndependent E (fun j : Fin (Module.finrank F C) ↦ (bC j : ι → F))
        (bC.linearIndependent.map' C.subtype C.ker_subtype)
    have hspan_CE :
        Submodule.span E (Set.range fun j : Fin (Module.finrank F C) ↦ embed (bC j : ι → F)) =
          CE := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(bC j : ι → F), (bC j).2, rfl⟩
      · dsimp [CE]
        rw [extensionCode_def, Submodule.span_le]
        rintro _ ⟨w, hwC, rfl⟩
        have hw_sum :
            w = ∑ j : Fin (Module.finrank F C), bC.repr ⟨w, hwC⟩ j • (bC j : ι → F) := by
          have h := congrArg Subtype.val (bC.sum_repr ⟨w, hwC⟩)
          rw [Submodule.coe_sum] at h
          exact h.symm
        have hembed_sum : embed w =
            ∑ j : Fin (Module.finrank F C),
              algebraMap F E (bC.repr ⟨w, hwC⟩ j) • embed (bC j : ι → F) := by
          ext i
          conv_lhs => rw [hw_sum]
          simp [embed, Finset.sum_apply, Algebra.smul_def, map_sum, map_mul]
        change embed w ∈ _
        rw [hembed_sum]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hspan_CE, finrank_span_eq_card hli_E, Fintype.card_fin]
  have hCE_chain : IsChainedCode CE := by
    rcases hC with ⟨c, hli, hghw⟩
    have hli_E : LinearIndependent E (fun j : Fin (Module.finrank F C) ↦ embed (c j : ι → F)) :=
      embed_linearIndependent E (fun j : Fin (Module.finrank F C) ↦ (c j : ι → F)) hli
    refine ⟨fun j ↦ ⟨embed (c (j.cast hCE_dim) : ι → F),
        Submodule.subset_span ⟨_, (c (j.cast hCE_dim)).2, rfl⟩⟩,
      hli_E.comp _ (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)), ?_⟩
    intro r
    have hr_ghw := hghw (r.cast hCE_dim)
    simp only [Fin.val_cast] at hr_ghw
    rw [generalizedHammingWeight_extensionCode, hr_ghw]
    congr 1
    ext i
    simp only [Set.mem_iUnion, Function.mem_support, embed, ne_eq, map_eq_zero]
    exact ⟨fun ⟨j, hjr, hne⟩ ↦
        ⟨j.cast hCE_dim.symm,
          Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hjr), hne⟩,
      fun ⟨j, hjr, hne⟩ ↦
        ⟨j.cast hCE_dim,
          Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hjr), hne⟩⟩
  have hcardE : Fintype.card E = Fintype.card F ^ t := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hfinrank]
  rw [generalizedCoveringRadius_eq_coveringRadius_extensionCode C hfinrank]
  refine (coveringRadius_le_ghw_bound hCE_chain).trans_eq ?_
  rw [ghwCoveringBound_def, hCE_dim, hcardE]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [generalizedHammingWeight_extensionCode, generalizedHammingWeight_extensionCode]

end GeneralizedCoveringBound

end Papers.arxiv_2305_05157
