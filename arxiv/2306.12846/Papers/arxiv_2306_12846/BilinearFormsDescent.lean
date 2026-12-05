module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.BilinearForms

import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Descent of Invariant Bilinear and Sesquilinear Forms to R-Representations

Formalization of Equation `(4.7)` and Proposition 4.17 of Subsection 4.3 of Hongsheng Hu,
*"Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs"*
(`arXiv:2306.12846`), assuming finite Coxeter matrix entries `M r t ≠ 0`:

* **Equation `(4.7)`** (`invariants_le_ker_of_isInvariantForm`,
  `invariants_le_ker_of_isInvariantSesqForm`): any `W`-invariant bilinear or sesquilinear form on
  `ggrRep cs c` vanishes identically on `(ggrRep cs c).invariants` on both left and right.
* **Proposition 4.17** (`exists_nonzero_isInvariantForm_rRep_iff`,
  `exists_nonzero_isInvariantSesqForm_rRep_iff`): when `c.assocGraph` is connected and
  `π : ggrRep cs c ↠ ρ` is a surjective intertwining map onto an R-representation `ρ`, `ρ` admits a
  nonzero `W`-invariant bilinear (resp. sesquilinear) form iff `ggrRep cs c` does.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

section Proposition416

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma mem_span_single_one_univ {B : Type*} (w : B →₀ ℂ) :
    w ∈ Submodule.span ℂ (Set.range fun r : B ↦ Finsupp.single r (1 : ℂ)) := by
  have hw : w ∈ (⊤ : Submodule ℂ (B →₀ ℂ)) := trivial
  rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single] at hw
  simpa [Set.image_univ] using hw

/-- **Equation `(4.7)` (bilinear)**: Any `W`-invariant bilinear form `Φ` on `ggrRep cs c` vanishes
on `(ggrRep cs c).invariants` on the left and right. -/
theorem invariants_le_ker_of_isInvariantForm (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {Φ : LinearMap.BilinForm ℂ (B →₀ ℂ)}
    (hΦ : TauCeti.Representation.IsInvariantForm (ggrRep cs c) Φ)
    {v : B →₀ ℂ} (hv : v ∈ (ggrRep cs c).invariants) (w : B →₀ ℂ) :
    Φ v w = 0 ∧ Φ w v = 0 := by
  have hsing : ∀ r : B, Φ v (Finsupp.single r 1) = 0 ∧ Φ (Finsupp.single r 1) v = 0 := fun r ↦ by
    have hvr : ggrRep cs c (cs.simple r) v = v :=
      (Representation.mem_invariants _ v).mp hv (cs.simple r)
    have h1 := hΦ.apply (cs.simple r) v (Finsupp.single r 1)
    have h2 := hΦ.apply (cs.simple r) (Finsupp.single r 1) v
    rw [hvr, ggrRep_simple_single_self, map_neg] at h1
    rw [hvr, ggrRep_simple_single_self, map_neg, LinearMap.neg_apply] at h2
    exact ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2⟩
  exact ⟨Submodule.span_induction (p := fun y _ ↦ Φ v y = 0)
      (by rintro _ ⟨r, rfl⟩; exact (hsing r).1) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
      (mem_span_single_one_univ w),
    Submodule.span_induction (p := fun y _ ↦ Φ y v = 0)
      (by rintro _ ⟨r, rfl⟩; exact (hsing r).2) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
      (mem_span_single_one_univ w)⟩

/-- **Equation `(4.7)` (sesquilinear)**: Any `W`-invariant sesquilinear form `H` on `ggrRep cs c`
vanishes on `(ggrRep cs c).invariants` on the left and right. -/
theorem invariants_le_ker_of_isInvariantSesqForm (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {H : (B →₀ ℂ) →ₗ⋆[ℂ] (B →₀ ℂ) →ₗ[ℂ] ℂ}
    (hH : Representation.IsInvariantSesqForm (ggrRep cs c) H)
    {v : B →₀ ℂ} (hv : v ∈ (ggrRep cs c).invariants) (w : B →₀ ℂ) :
    H v w = 0 ∧ H w v = 0 := by
  have hsing : ∀ r : B, H v (Finsupp.single r 1) = 0 ∧ H (Finsupp.single r 1) v = 0 := fun r ↦ by
    have hvr : ggrRep cs c (cs.simple r) v = v :=
      (Representation.mem_invariants _ v).mp hv (cs.simple r)
    have h1 := hH.apply (cs.simple r) v (Finsupp.single r 1)
    have h2 := hH.apply (cs.simple r) (Finsupp.single r 1) v
    rw [hvr, ggrRep_simple_single_self, map_neg] at h1
    rw [hvr, ggrRep_simple_single_self, map_neg, LinearMap.neg_apply] at h2
    exact ⟨by linear_combination -h1 / 2, by linear_combination -h2 / 2⟩
  exact ⟨Submodule.span_induction (p := fun y _ ↦ H v y = 0)
      (by rintro _ ⟨r, rfl⟩; exact (hsing r).1) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
      (mem_span_single_one_univ w),
    Submodule.span_induction (p := fun y _ ↦ H y v = 0)
      (by rintro _ ⟨r, rfl⟩; exact (hsing r).2) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun a _ _ ha ↦ by
        simp only [map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero])
      (mem_span_single_one_univ w)⟩

/-- **Proposition 4.17(1)**: If `c.assocGraph` is connected and `π : ggrRep cs c ↠ ρ` is a
surjective intertwining map onto an R-representation `ρ`, then `ρ` admits a nonzero `W`-invariant
bilinear form iff `ggrRep cs c` does (iff `c.assocChar u ∈ {1, -1}` for all `u`). -/
theorem exists_nonzero_isInvariantForm_rRep_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    (∃ Ψ : LinearMap.BilinForm ℂ V, TauCeti.Representation.IsInvariantForm ρ Ψ ∧ Ψ ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology,
        c.assocChar u = 1 ∨ c.assocChar u = -1 := by
  rw [← exists_nonzero_isInvariantForm_ggrRep_iff cs c hconn]
  constructor
  · rintro ⟨Ψ, hΨ, hΨ0⟩
    refine ⟨Ψ.compl₁₂ π.toLinearMap π.toLinearMap, ?_, fun h0 ↦ hΨ0 ?_⟩
    · rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
      have hgx : π (ggrRep cs c g x) = ρ g (π x) :=
        LinearMap.congr_fun (π.isIntertwining' g) x
      have hgy : π (ggrRep cs c g y) = ρ g (π y) :=
        LinearMap.congr_fun (π.isIntertwining' g) y
      change Ψ (π (ggrRep cs c g x)) (π (ggrRep cs c g y)) = Ψ (π x) (π y)
      rw [hgx, hgy, hΨ.apply]
    · ext x y; obtain ⟨x', rfl⟩ := hπ x; obtain ⟨y', rfl⟩ := hπ y
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 x') y'
  · rintro ⟨Φ, hΦ, hΦ0⟩
    have hker := ker_le_invariants_ggrRep_of_surj_rRep cs c hρ π hπ
    have hss := diag_ne_zero_of_nonzero_bilin cs c hconn hΦ hΦ0
    let K := LinearMap.ker π.toLinearMap
    let e := π.toLinearMap.quotKerEquivOfSurjective hπ
    have hinv_mem : ∀ {x : B →₀ ℂ}, x ∈ K → x ∈ (ggrRep cs c).invariants := fun hx ↦
      (mem_invariantsSubrepresentation_iff (ggrRep cs c) _).mp (hker hx)
    have hK_ker : K ≤ LinearMap.ker Φ := fun x hx ↦
      LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦
        (invariants_le_ker_of_isInvariantForm cs c hΦ (hinv_mem hx) y).1)
    have hK_ker2 : K ≤ LinearMap.ker Φ.flip := fun y hy ↦
      LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦
        (invariants_le_ker_of_isInvariantForm cs c hΦ (hinv_mem hy) x).2)
    let Φq : LinearMap.BilinForm ℂ ((B →₀ ℂ) ⧸ K) := LinearMap.liftQ₂ K K Φ hK_ker hK_ker2
    refine ⟨Φq.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap, ?_, ?_⟩
    · rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y
      obtain ⟨x', rfl⟩ := hπ x; obtain ⟨y', rfl⟩ := hπ y
      have he : ∀ z : B →₀ ℂ, e.symm (π z) = Submodule.Quotient.mk z := fun z ↦
        e.injective (by rw [e.apply_symm_apply]; rfl)
      have hg : ∀ z : B →₀ ℂ, π (ggrRep cs c g z) = ρ g (π z) := fun z ↦
        LinearMap.congr_fun (π.isIntertwining' g) z
      change Φq (e.symm (ρ g (π x'))) (e.symm (ρ g (π y'))) = Φq (e.symm (π x')) (e.symm (π y'))
      rw [← hg x', ← hg y', he, he, he, he]
      have hl : ∀ u v : B →₀ ℂ, Φq (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = Φ u v :=
        fun u v ↦ LinearMap.liftQ₂_mk (f := Φ) hK_ker hK_ker2 u v
      rw [hl, hl]
      exact hΦ.apply g x' y'
    · intro h0; obtain ⟨s₀⟩ := hconn.nonempty
      have hval := DFunLike.congr_fun (DFunLike.congr_fun h0 (π (Finsupp.single s₀ 1)))
        (π (Finsupp.single s₀ 1))
      have he : e.symm (π (Finsupp.single s₀ 1)) = Submodule.Quotient.mk (Finsupp.single s₀ 1) :=
        e.injective (by rw [e.apply_symm_apply]; rfl)
      change Φq (e.symm (π (Finsupp.single s₀ 1))) (e.symm (π (Finsupp.single s₀ 1))) = 0 at hval
      rw [he] at hval
      have hl : Φq (Submodule.Quotient.mk (Finsupp.single s₀ 1))
          (Submodule.Quotient.mk (Finsupp.single s₀ 1)) =
          Φ (Finsupp.single s₀ 1) (Finsupp.single s₀ 1) :=
        LinearMap.liftQ₂_mk (f := Φ) hK_ker hK_ker2 (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)
      rw [hl] at hval
      exact hss s₀ hval

/-- **Proposition 4.17(2)**: Under the same hypotheses, `ρ` admits a nonzero `W`-invariant
sesquilinear form iff `ggrRep cs c` does (iff `‖(c.assocChar u : ℂ)‖ = 1` for all `u`). -/
theorem exists_nonzero_isInvariantSesqForm_rRep_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    (∃ H' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, Representation.IsInvariantSesqForm ρ H' ∧ H' ≠ 0) ↔
      ∀ u : Multiplicative c.assocGraph.FirstHomology, ‖(c.assocChar u : ℂ)‖ = 1 := by
  rw [← exists_nonzero_isInvariantSesqForm_ggrRep_iff cs c hconn]
  constructor
  · rintro ⟨H', hH', hH'0⟩
    refine ⟨(H'.comp π.toLinearMap).compl₂ π.toLinearMap, ?_, fun h0 ↦ hH'0 ?_⟩
    · rw [Representation.isInvariantSesqForm_iff]; intro g x y
      have hgx : π (ggrRep cs c g x) = ρ g (π x) :=
        LinearMap.congr_fun (π.isIntertwining' g) x
      have hgy : π (ggrRep cs c g y) = ρ g (π y) :=
        LinearMap.congr_fun (π.isIntertwining' g) y
      change H' (π (ggrRep cs c g x)) (π (ggrRep cs c g y)) = H' (π x) (π y)
      rw [hgx, hgy, hH'.apply]
    · refine LinearMap.ext₂ fun x y ↦ ?_
      obtain ⟨x', rfl⟩ := hπ x; obtain ⟨y', rfl⟩ := hπ y
      simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 x') y'
  · rintro ⟨H, hH, hH0⟩
    have hker := ker_le_invariants_ggrRep_of_surj_rRep cs c hρ π hπ
    have hss := diag_ne_zero_of_nonzero_sesq cs c hconn hH hH0
    let K := LinearMap.ker π.toLinearMap
    let e := π.toLinearMap.quotKerEquivOfSurjective hπ
    have hinv_mem : ∀ {x : B →₀ ℂ}, x ∈ K → x ∈ (ggrRep cs c).invariants := fun hx ↦
      (mem_invariantsSubrepresentation_iff (ggrRep cs c) _).mp (hker hx)
    have hK_ker : K ≤ LinearMap.ker H := fun x hx ↦
      LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦
        (invariants_le_ker_of_isInvariantSesqForm cs c hH (hinv_mem hx) y).1)
    have hK_ker2 : K ≤ LinearMap.ker H.flip := fun y hy ↦
      LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦
        (invariants_le_ker_of_isInvariantSesqForm cs c hH (hinv_mem hy) x).2)
    let Hq : ((B →₀ ℂ) ⧸ K) →ₗ⋆[ℂ] ((B →₀ ℂ) ⧸ K) →ₗ[ℂ] ℂ :=
      LinearMap.liftQ₂ K K H hK_ker hK_ker2
    refine ⟨(Hq.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap, ?_, ?_⟩
    · rw [Representation.isInvariantSesqForm_iff]; intro g x y
      obtain ⟨x', rfl⟩ := hπ x; obtain ⟨y', rfl⟩ := hπ y
      have he : ∀ z : B →₀ ℂ, e.symm (π z) = Submodule.Quotient.mk z := fun z ↦
        e.injective (by rw [e.apply_symm_apply]; rfl)
      have hg : ∀ z : B →₀ ℂ, π (ggrRep cs c g z) = ρ g (π z) := fun z ↦
        LinearMap.congr_fun (π.isIntertwining' g) z
      change Hq (e.symm (ρ g (π x'))) (e.symm (ρ g (π y'))) = Hq (e.symm (π x')) (e.symm (π y'))
      rw [← hg x', ← hg y', he, he, he, he]
      have hl : ∀ u v : B →₀ ℂ, Hq (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = H u v :=
        fun u v ↦ LinearMap.liftQ₂_mk (f := H) hK_ker hK_ker2 u v
      rw [hl, hl]
      exact hH.apply g x' y'
    · intro h0; obtain ⟨s₀⟩ := hconn.nonempty
      have hval := DFunLike.congr_fun (DFunLike.congr_fun h0 (π (Finsupp.single s₀ 1)))
        (π (Finsupp.single s₀ 1))
      have he : e.symm (π (Finsupp.single s₀ 1)) = Submodule.Quotient.mk (Finsupp.single s₀ 1) :=
        e.injective (by rw [e.apply_symm_apply]; rfl)
      change Hq (e.symm (π (Finsupp.single s₀ 1))) (e.symm (π (Finsupp.single s₀ 1))) = 0 at hval
      rw [he] at hval
      have hl : Hq (Submodule.Quotient.mk (Finsupp.single s₀ 1))
          (Submodule.Quotient.mk (Finsupp.single s₀ 1)) =
          H (Finsupp.single s₀ 1) (Finsupp.single s₀ 1) :=
        LinearMap.liftQ₂_mk (f := H) hK_ker hK_ker2 (Finsupp.single s₀ 1) (Finsupp.single s₀ 1)
      rw [hl] at hval
      exact hss s₀ hval

end Proposition416

end Papers.arxiv_2306_12846
