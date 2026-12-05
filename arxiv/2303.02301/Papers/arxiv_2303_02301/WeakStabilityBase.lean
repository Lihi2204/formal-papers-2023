module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.CStarAlgebra.Exactness
public import PaperLib.Analysis.CStarAlgebra.Perturbation
public import Papers.arxiv_2303_02301.SimpleComputable

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Section 2 Foundations: Type-0 Reflection, Proposition 2, and Lipschitz Bounds

This module establishes universe-polymorphic `Type 0` reflection of presented C\*-algebras,
Proposition 2 (`main.tex:287`), 1-to-1 recalls of Lemmas 4, 5, and 7 (`main.tex:341, 347, 401`),
and computable `⋆`-polynomial truncation and Lipschitz helpers for Section 2 of `arXiv:2303.02301`.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section TypeZeroReflection

universe u v

/-- Relations in `Type` capturing the exact `⋆`-polynomial operator norms of `PC : Presentation C`
for any unital C*-algebra `C : Type u`. -/
noncomputable def pcRelations {C : Type u} [CStarAlgebra C] (PC : Presentation C) :
    Set (CStarRelation ℕ) :=
  {r | ‖TauCeti.StarPolynomial.lift PC.gen r.poly‖ ≤ r.bound}

theorem hasGeneratorBounds_pcRelations {C : Type u} [CStarAlgebra C] (PC : Presentation C) :
    HasGeneratorBounds (pcRelations PC) :=
  fun n ↦ ⟨⟨TauCeti.StarPolynomial.X n, ‖PC.gen n‖, norm_nonneg _⟩,
    by simp [pcRelations], rfl⟩

/-- Separable `Type` (`Type 0`) universal model of a presented unital C*-algebra `C : Type u`. -/
abbrev PresentationType0 {C : Type u} [CStarAlgebra C] (PC : Presentation C) : Type :=
  UniversalCStarAlgebra (pcRelations PC) (hasGeneratorBounds_pcRelations PC)

/-- Isometric unital `⋆`-isomorphism `PresentationType0 PC ≃⋆ₐ[ℂ] C`. -/
noncomputable def presentationEquivType0 {C : Type u} [CStarAlgebra C] (PC : Presentation C) :
    PresentationType0 PC ≃⋆ₐ[ℂ] C := by
  let ℛ := pcRelations PC
  let hℛ := hasGeneratorBounds_pcRelations PC
  let ι := UniversalCStarAlgebra.ι ℛ hℛ
  let Φ : PresentationType0 PC →⋆ₐ[ℂ] C :=
    UniversalCStarAlgebra.lift ℛ hℛ PC.gen fun _ hr ↦ hr
  have hΦ_ι : ∀ n : ℕ, Φ (ι n) = PC.gen n := fun n ↦ UniversalCStarAlgebra.lift_ι PC.gen _ n
  have hΦ_poly : ∀ P : TauCeti.StarPolynomial ℂ ℕ,
      Φ (UniversalCStarAlgebra.polyHom ℛ hℛ P) = TauCeti.StarPolynomial.lift PC.gen P := by
    intro P
    rw [← UniversalCStarAlgebra.lift_ι_eq_polyHom]
    have hcomp : Φ.comp (TauCeti.StarPolynomial.lift ι) = TauCeti.StarPolynomial.lift PC.gen :=
      TauCeti.StarPolynomial.hom_ext fun n ↦ by simp [hΦ_ι n]
    exact DFunLike.congr_fun hcomp P
  have hnorm_poly : ∀ P : TauCeti.StarPolynomial ℂ ℕ,
      ‖UniversalCStarAlgebra.polyHom ℛ hℛ P‖ = ‖TauCeti.StarPolynomial.lift PC.gen P‖ := by
    intro P
    apply le_antisymm
    · rw [← UniversalCStarAlgebra.lift_ι_eq_polyHom]
      have hmem : (⟨P, ‖TauCeti.StarPolynomial.lift PC.gen P‖, norm_nonneg _⟩ : CStarRelation ℕ) ∈
          ℛ := by simp [ℛ, pcRelations]
      exact UniversalCStarAlgebra.isRepresentation_ι ℛ hℛ _ hmem
    · rw [UniversalCStarAlgebra.norm_polyHom]
      exact norm_lift_le_univSeminorm hℛ (fun _ hr ↦ hr) P
  have hisom_norm : ∀ x : PresentationType0 PC, ‖Φ x‖ = ‖x‖ := by
    intro x
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom x)
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := Metric.mem_closure_iff.mp
      (UniversalCStarAlgebra.denseRange_polyHom ℛ hℛ x) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hP
    let y := UniversalCStarAlgebra.polyHom ℛ hℛ P
    have hΦ_xy : ‖Φ y - Φ x‖ ≤ ‖x - y‖ := by
      rw [← map_sub, norm_sub_rev x]
      exact NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom (y - x)
    calc
      ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        have : x = (x - y) + y := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      _ = ‖x - y‖ + ‖Φ y‖ := by rw [hnorm_poly P, ← hΦ_poly P]
      _ ≤ ‖x - y‖ + (‖Φ y - Φ x‖ + ‖Φ x‖) := by
        refine add_le_add le_rfl ?_
        have : Φ y = (Φ y - Φ x) + Φ x := by abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      _ ≤ ‖x - y‖ + (‖x - y‖ + ‖Φ x‖) := by gcongr
      _ < ε / 2 + (ε / 2 + ‖Φ x‖) := by linarith
      _ = ‖Φ x‖ + ε := by ring
  have hinj : Function.Injective Φ := fun x y h ↦ by
    have h0 : ‖x - y‖ = 0 := by rw [← hisom_norm, map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective Φ := by
    intro c
    have hex_q : ∀ k : ℕ, ∃ q : RatStarPoly ℕ,
        ‖c - q.eval PC.gen‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp
        (PC.denseRange_eval c) ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
      exact ⟨q, by simpa [dist_eq_norm] using hq⟩
    let xSeq (k : ℕ) : PresentationType0 PC := (hex_q k).choose.eval ι
    have hΦ_seq : ∀ k : ℕ, Φ (xSeq k) = (hex_q k).choose.eval PC.gen := fun k ↦ by
      dsimp [xSeq]
      rw [RatStarPoly.map_eval Φ]
      congr 1; funext n; exact hΦ_ι n
    have hcauchy : CauchySeq xSeq := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun k ↦ ?_
      rw [dist_eq_norm, ← hisom_norm, map_sub, hΦ_seq, hΦ_seq, one_mul]
      have h1 := (hex_q k).choose_spec
      have h2 := (hex_q (k + 1)).choose_spec
      have hsplit : (hex_q k).choose.eval PC.gen - (hex_q (k + 1)).choose.eval PC.gen =
          ((hex_q k).choose.eval PC.gen - c) + (c - (hex_q (k + 1)).choose.eval PC.gen) := by
        abel
      rw [hsplit]
      have h1' : ‖(hex_q k).choose.eval PC.gen - c‖ < (1 / 2 : ℝ) ^ (k + 1) := by
        rwa [norm_sub_rev]
      have hpow : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ, pow_succ, pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      exact (norm_add_le _ _).trans ((add_lt_add h1' h2).le.trans hpow)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x, ?_⟩
    have hcont_Φ : Continuous Φ := by
      refine continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {b} hb ↦ ?_⟩
      simpa [dist_eq_norm, ← map_sub, hisom_norm] using hb
    have ht1 : Tendsto (fun k ↦ Φ (xSeq k)) atTop (𝓝 (Φ x)) :=
      (hcont_Φ.tendsto x).comp hx
    have ht2 : Tendsto (fun k ↦ Φ (xSeq k)) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, hΦ_seq, norm_sub_rev]
      have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact ((hex_q k).choose_spec.trans_le hle).trans hK
    exact tendsto_nhds_unique ht1 ht2
  let e := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  exact
    { Φ with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_smul' := map_smul Φ }

/-- Canonical `Presentation` of `PresentationType0 PC` intertwined with `PC`. -/
noncomputable def presentationType0 {C : Type u} [CStarAlgebra C] (PC : Presentation C) :
    Presentation (PresentationType0 PC) where
  gen := UniversalCStarAlgebra.ι (pcRelations PC) (hasGeneratorBounds_pcRelations PC)
  denseRange_eval := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    let e := presentationEquivType0 PC
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp (PC.denseRange_eval (e x)) ε hε
    refine ⟨q.eval (UniversalCStarAlgebra.ι _ _), ⟨q, rfl⟩, ?_⟩
    have heq : e (q.eval (UniversalCStarAlgebra.ι _ _)) = q.eval PC.gen := by
      change e.toStarAlgHom (q.eval (UniversalCStarAlgebra.ι _ _)) = q.eval PC.gen
      rw [RatStarPoly.map_eval]
      congr 1; funext n
      exact UniversalCStarAlgebra.lift_ι PC.gen _ n
    rw [dist_eq_norm, ← StarAlgEquiv.norm_map e, map_sub, heq]
    simpa [dist_eq_norm] using hq

theorem presentationEquivType0_gen {C : Type u} [CStarAlgebra C] (PC : Presentation C) (n : ℕ) :
    presentationEquivType0 PC ((presentationType0 PC).gen n) = PC.gen n :=
  UniversalCStarAlgebra.lift_ι PC.gen _ n

end TypeZeroReflection

section Proposition2AndPerturbationRecalls

/-- **Proposition 2** (`main.tex:287–293`): If the Kirchberg Embedding Conjecture (KEP) holds, then
every simple weakly stable finitely presented C*-algebra is exact. -/
theorem isExactCStarAlgebra_of_kep_of_simple_weaklyStable (hKEP : KirchbergEmbeddingConjecture)
    {l m : ℕ} (P : FinitePresentation l m) (hsimple : IsSimpleCStarAlgebra P.Algebra)
    (hws : IsWeaklyStable P) : IsExactCStarAlgebra P.Algebra := by
  have hmain : ∀ [Nontrivial P.Algebra] [IsSimpleRing P.Algebra] [Nontrivial (CuntzAlgebra 2)],
      IsExactCStarAlgebra P.Algebra := by
    intro _ _ _
    obtain ⟨𝒰, -, ψ, -⟩ := (kirchbergEmbeddingConjecture_iff.mp hKEP).exists_embedding P.Algebra
    obtain ⟨δ, hδ, hmod⟩ := hws 1 zero_lt_one
    have hex_x : ∀ k : Fin l, ∃ x : BoundedFamily (fun _ : ℕ ↦ CuntzAlgebra 2),
        Ultraproduct.mk 𝒰 x = ψ (P.gen k) :=
      fun k ↦ Ultraproduct.mk_surjective 𝒰 (ψ (P.gen k))
    let x (k : Fin l) : BoundedFamily (fun _ : ℕ ↦ CuntzAlgebra 2) := (hex_x k).choose
    have hx_mk : ∀ k : Fin l, Ultraproduct.mk 𝒰 (x k) = ψ (P.gen k) :=
      fun k ↦ (hex_x k).choose_spec
    have hev_bounds : ∀ k : Fin l, ∀ᶠ n in (𝒰 : Filter ℕ), ‖x k n‖ ≤ P.bounds k + δ := by
      intro k
      have hlim : ‖Ultraproduct.mk 𝒰 (x k)‖ < P.bounds k + δ := by
        rw [hx_mk k]
        calc
          ‖ψ (P.gen k)‖ ≤ ‖P.gen k‖ :=
            NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom (P.gen k)
          _ ≤ P.bounds k := P.norm_gen_le k
          _ < P.bounds k + δ := by linarith
      filter_upwards [(Ultraproduct.tendsto_norm (x k)).eventually (isOpen_Iio.mem_nhds hlim)]
        with n hn
      exact hn.le
    have hev_rels : ∀ i : Fin m, ∀ᶠ n in (𝒰 : Filter ℕ),
        ‖TauCeti.StarPolynomial.lift (fun k ↦ x k n) (P.rels i)‖ ≤ δ := by
      intro i
      have hzero :
          TauCeti.StarPolynomial.lift (fun k ↦ Ultraproduct.mk 𝒰 (x k)) (P.rels i) = 0 := by
        have hfun : (fun k ↦ Ultraproduct.mk 𝒰 (x k)) = fun k ↦ ψ (P.gen k) := funext hx_mk
        rw [hfun]
        have hcomp : ψ.comp (TauCeti.StarPolynomial.lift P.gen) =
            TauCeti.StarPolynomial.lift (fun k ↦ ψ (P.gen k)) :=
          TauCeti.StarPolynomial.hom_ext fun _ ↦ by simp
        rw [← DFunLike.congr_fun hcomp (P.rels i), StarAlgHom.comp_apply, P.lift_rels_gen i,
          map_zero]
      have ht := Ultraproduct.tendsto_norm_starPolynomial_lift (𝒰 := 𝒰) x (P.rels i)
      rw [hzero, norm_zero] at ht
      filter_upwards [ht.eventually (isOpen_Iio.mem_nhds hδ)] with n hn
      exact hn.le
    have hev_all : ∀ᶠ n in (𝒰 : Filter ℕ),
        (∀ i : Fin m, ‖TauCeti.StarPolynomial.lift (fun k ↦ x k n) (P.rels i)‖ ≤ δ) ∧
        (∀ k : Fin l, ‖x k n‖ ≤ P.bounds k + δ) :=
      (Filter.eventually_all.mpr hev_rels).and (Filter.eventually_all.mpr hev_bounds)
    obtain ⟨n₀, hn₀_rels, hn₀_bounds⟩ := hev_all.exists
    obtain ⟨φ, -⟩ := hmod (fun k ↦ x k n₀) hn₀_rels hn₀_bounds
    have hφ_inj : Function.Injective φ := RingHom.injective φ.toRingHom
    exact (isExactCStarAlgebra_cuntzAlgebra (n := 2) (by decide)).of_injective_starAlgHom φ hφ_inj
  have hring : IsSimpleRing P.Algebra :=
    (isSimpleCStarAlgebra_iff_isSimpleRing P.Algebra).mp hsimple
  exact @hmain (isSimpleRing_iff_isTwoSided_imp.mp hring).1 hring
    (CuntzAlgebra.nontrivial_of_pos (by decide))

/-- **Lemma 4** (`\label{aunu}`, `main.tex:341–342`): if `0 < δ < ε < 1` and `a` in a unital
C*-algebra `A` satisfies `‖a* a - 1‖ ≤ δ` and `‖a a* - 1‖ ≤ δ`, then there is a unitary
`u ∈ unitary A` with `‖a - u‖ < ε`. -/
theorem lemma_aunu {A : Type*} [CStarAlgebra A] {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hε : ε < 1) (a : A) (h1 : ‖star a * a - 1‖ ≤ δ) (h2 : ‖a * star a - 1‖ ≤ δ) :
    ∃ u ∈ unitary A, ‖a - u‖ < ε :=
  PaperLib.CStarAlgebra.exists_unitary_near_of_almost_unitary hδ hδε hε a h1 h2

/-- **Lemma 5** (`\label{apnp}`, `main.tex:347–348`): if `0 < ε < 1`, `0 < δ < ε² / 8`, `‖a‖ ≤ 2`,
`‖a - a*‖ ≤ δ`, and `‖a - a²‖ ≤ δ`, then there is a star projection `p : A` with `‖a - p‖ < ε`. -/
theorem lemma_apnp {A : Type*} [CStarAlgebra A] {δ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ : δ < ε ^ 2 / 8) (a : A) (ha : ‖a‖ ≤ 2) (hsa : ‖a - star a‖ ≤ δ)
    (hidem : ‖a - a ^ 2‖ ≤ δ) :
    ∃ p : A, IsStarProjection p ∧ ‖a - p‖ < ε :=
  PaperLib.CStarAlgebra.exists_isStarProjection_near_of_almost_projection
    hε0 hε1 hδ0 hδ a ha hsa hidem

/-- **Lemma 7** (`\label{apinpi}`, `main.tex:401–402`): if `0 < ε < 1`, `0 < δ < 2⁻¹⁶ ε⁸`, and
`p₁, p₂ : A` are star projections with `‖a* a - p₁‖ ≤ δ` and `‖a a* - p₂‖ ≤ δ`, then there is a
partial isometry `v : A` with `‖a - v‖ < ε`, `v* v = p₁`, and `v v* = p₂`. -/
theorem lemma_apinpi {A : Type*} [CStarAlgebra A] {δ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ : δ < (2 : ℝ) ^ (-16 : ℤ) * ε ^ 8) (a p₁ p₂ : A)
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (h1 : ‖star a * a - p₁‖ ≤ δ) (h2 : ‖a * star a - p₂‖ ≤ δ) :
    ∃ v : A, TauCeti.IsPartialIsometry v ∧ ‖a - v‖ < ε ∧ star v * v = p₁ ∧ v * star v = p₂ :=
  PaperLib.CStarAlgebra.exists_isPartialIsometry_near_of_almost_partialIsometry
    hε0 hε1 hδ0 hδ a p₁ p₂ hp₁ hp₂ h1 h2

end Proposition2AndPerturbationRecalls

section TruncationAndLipschitzHelpers

/-- Extend `z : Fin l → α` by `0` on indices `v ≥ l`. -/
def extendFin {l : ℕ} {α : Type*} [Zero α] (z : Fin l → α) (v : ℕ) : α :=
  if h : v < l then z ⟨v, h⟩ else 0

@[simp] theorem extendFin_lt {l : ℕ} {α : Type*} [Zero α] (z : Fin l → α) {v : ℕ} (h : v < l) :
    extendFin z v = z ⟨v, h⟩ := by unfold extendFin; exact dite_eq_left h

@[simp] theorem extendFin_not_lt {l : ℕ} {α : Type*} [Zero α] (z : Fin l → α) {v : ℕ}
    (h : ¬ v < l) : extendFin z v = 0 := by unfold extendFin; exact dite_eq_right h

theorem extendFin_val {l : ℕ} {α : Type*} [Zero α] (z : Fin l → α) (k : Fin l) :
    extendFin z k.val = z k := by unfold extendFin; exact dite_eq_left k.isLt

theorem natGen_eq_extendFin {l m : ℕ} (P : FiniteCEPresentation l m) :
    P.natGen = extendFin P.gen := by
  funext v
  by_cases hv : v < l <;> simp [hv]

/-- Drop monomials containing any variable index `≥ l` (which evaluate to `0` on `extendFin z`). -/
def truncateVars (l : ℕ) (p : RatStarPoly ℕ) : RatStarPoly ℕ :=
  p.filter fun t ↦ t.2.all fun lit ↦ decide (lit.1 < l)

@[simp] theorem truncateVars_nil (l : ℕ) : truncateVars l [] = [] := by unfold truncateVars; rfl

theorem truncateVars_idem (l : ℕ) (p : RatStarPoly ℕ) :
    truncateVars l (truncateVars l p) = truncateVars l p := by
  dsimp [truncateVars]
  rw [List.filter_filter]
  congr 1; funext t; simp

theorem mem_truncateVars_iff {l : ℕ} {t : GaussianRat × RatStarMonom ℕ} {p : RatStarPoly ℕ} :
    t ∈ truncateVars l p ↔ t ∈ p ∧ ∀ lit ∈ t.2, lit.1 < l := by
  simp [truncateVars]

theorem truncateVars_eq_self_of_forall_lt {l : ℕ} {p : RatStarPoly ℕ}
    (h : ∀ t ∈ p, ∀ lit ∈ t.2, lit.1 < l) : truncateVars l p = p := by
  dsimp [truncateVars]
  rw [List.filter_eq_self]
  intro t ht
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact h t ht

theorem truncateVars_add (l : ℕ) (p q : RatStarPoly ℕ) :
    truncateVars l (RatStarPoly.add p q) =
      RatStarPoly.add (truncateVars l p) (truncateVars l q) := by
  simp [truncateVars, RatStarPoly.add_eq, List.filter_append]

@[simp] private lemma truncateVars_cons (l : ℕ) (hd : GaussianRat × RatStarMonom ℕ)
    (tl : RatStarPoly ℕ) :
    truncateVars l (hd :: tl) =
      if (hd.2.all fun lit ↦ decide (lit.1 < l)) = true then hd :: truncateVars l tl
      else truncateVars l tl := by
  unfold truncateVars
  exact List.filter_cons

theorem truncateVars_smul (l : ℕ) (c : GaussianRat) (p : RatStarPoly ℕ) :
    truncateVars l (RatStarPoly.smul c p) = RatStarPoly.smul c (truncateVars l p) := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rw [RatStarPoly.smul_cons, truncateVars_cons, truncateVars_cons]
    dsimp only
    by_cases h : (hd.2.all fun lit ↦ decide (lit.1 < l)) = true
    · rw [ite_eq_left h, ite_eq_left h, RatStarPoly.smul_cons, ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem truncateVars_sub (l : ℕ) (p q : RatStarPoly ℕ) :
    truncateVars l (RatStarPoly.sub p q) =
      RatStarPoly.sub (truncateVars l p) (truncateVars l q) := by
  rw [RatStarPoly.sub_eq, RatStarPoly.sub_eq, truncateVars_add, RatStarPoly.neg_eq,
    RatStarPoly.neg_eq, truncateVars_smul]

theorem truncateVars_var_of_lt {l k : ℕ} (hk : k < l) :
    truncateVars l (RatStarPoly.var k) = RatStarPoly.var k :=
  truncateVars_eq_self_of_forall_lt fun t ht lit hlit ↦ by
    rw [RatStarPoly.mem_var_iff] at ht
    subst ht
    simp only [List.mem_singleton] at hlit
    subst hlit
    exact hk

theorem primrec_truncateVars (l : ℕ) : Primrec (truncateVars l) := by
  unfold truncateVars
  have hall : Primrec fun t : GaussianRat × RatStarMonom ℕ ↦
      t.2.all fun lit ↦ decide (lit.1 < l) :=
    Primrec.list_all Primrec.snd
      (Primrec.to₂ ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const l)).decide))
  refine (Primrec.listFilter (Primrec.eq.comp hall (Primrec.const true))).of_eq fun L ↦ ?_
  rfl

/-- Convert any `p : RatStarPoly ℕ` into `RatStarPoly (Fin l)` by dropping variables `≥ l`. -/
def toFinPoly (l : ℕ) (p : RatStarPoly ℕ) : RatStarPoly (Fin l) :=
  p.filterMap fun t ↦
    if h : ∀ lit ∈ t.2, lit.1 < l then
      some (t.1, t.2.attach.map fun ⟨lit, hlit⟩ ↦ (⟨lit.1, h lit hlit⟩, lit.2))
    else
      none

@[simp] private lemma toFinPoly_nil (l : ℕ) : toFinPoly l [] = [] := by
  unfold toFinPoly; rfl

@[simp] private lemma toFinPoly_cons (l : ℕ) (hd : GaussianRat × RatStarMonom ℕ)
    (tl : RatStarPoly ℕ) :
    toFinPoly l (hd :: tl) =
      if h : ∀ lit ∈ hd.2, lit.1 < l then
        (hd.1, hd.2.attach.map fun ⟨lit, hlit⟩ ↦ (⟨lit.1, h lit hlit⟩, lit.2)) :: toFinPoly l tl
      else
        toFinPoly l tl := by
  unfold toFinPoly
  rw [List.filterMap_cons]
  by_cases h : ∀ lit ∈ hd.2, lit.1 < l
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]

theorem mapVars_val_toFinPoly (l : ℕ) (p : RatStarPoly ℕ) :
    (toFinPoly l p).mapVars Fin.val = truncateVars l p := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    have hiff : (m.all fun lit ↦ decide (lit.1 < l)) = true ↔ ∀ lit ∈ m, lit.1 < l := by
      simp
    rw [toFinPoly_cons, truncateVars_cons]
    dsimp only
    by_cases h : ∀ lit ∈ m, lit.1 < l
    · rw [dite_eq_left h, ite_eq_left (hiff.mpr h), RatStarPoly.mapVars_cons, ih]
      congr 2
      apply List.ext_getElem <;> simp
    · rw [dite_eq_right h, ite_eq_right (mt hiff.mp h)]
      exact ih

theorem eval_truncateVars_extendFin {l : ℕ} {B : Type*} [CStarAlgebra B]
    (z : Fin l → B) (p : RatStarPoly ℕ) :
    (truncateVars l p).eval (extendFin z) = p.eval (extendFin z) := by
  have hmon_zero : ∀ m : RatStarMonom ℕ, ¬ (∀ lit ∈ m, lit.1 < l) →
      TauCeti.StarPolynomial.lift (extendFin z) (RatStarPoly.monomToStarPolynomial m) = 0 := by
    intro m hm
    induction m with
    | nil => exact absurd (by simp) hm
    | cons lit tl ih =>
      by_cases hlit : lit.1 < l
      · have htl : ¬ (∀ x ∈ tl, x.1 < l) := fun h ↦ hm fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact hlit
          · exact h x hxtl
        rcases lit with ⟨v, (_ | _)⟩ <;> simp [ih htl]
      · have hzv : extendFin z lit.1 = 0 := extendFin_not_lt z hlit
        rcases lit with ⟨v, (_ | _)⟩ <;> simp [hzv]
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    have hiff : (m.all fun lit ↦ decide (lit.1 < l)) = true ↔ ∀ lit ∈ m, lit.1 < l := by simp
    rw [truncateVars_cons]
    dsimp only
    by_cases h : ∀ lit ∈ m, lit.1 < l
    · rw [ite_eq_left (hiff.mpr h)]
      simp only [RatStarPoly.eval_cons] at ih ⊢
      rw [ih]
    · rw [ite_eq_right (mt hiff.mp h)]
      simp only [RatStarPoly.eval_cons, hmon_zero m h, smul_zero, zero_add]
      exact ih

theorem eval_toFinPoly {l : ℕ} {B : Type*} [CStarAlgebra B] (z : Fin l → B) (p : RatStarPoly ℕ) :
    (toFinPoly l p).eval z = p.eval (extendFin z) := by
  calc
    (toFinPoly l p).eval z
        = ((toFinPoly l p).mapVars Fin.val).eval (extendFin z) := by
          rw [RatStarPoly.eval_mapVars]
          congr 1; funext k; simp
    _ = (truncateVars l p).eval (extendFin z) := by rw [mapVars_val_toFinPoly]
    _ = p.eval (extendFin z) := eval_truncateVars_extendFin z p

/-- Substitute `L.getD v []` for each variable `v : ℕ` in `p : RatStarPoly ℕ`. -/
def substList (L : List (RatStarPoly ℕ)) (p : RatStarPoly ℕ) : RatStarPoly ℕ :=
  p.subst fun v ↦ L.getD v []

theorem substList_eq_subst (L : List (RatStarPoly ℕ)) (p : RatStarPoly ℕ) :
    substList L p = p.subst (fun v ↦ L.getD v []) := by unfold substList; rfl

theorem eval_substList {B : Type*} [CStarAlgebra B] (L : List (RatStarPoly ℕ)) (y : ℕ → B)
    (p : RatStarPoly ℕ) :
    (substList L p).eval y = p.eval (fun v ↦ (L.getD v []).eval y) := by
  unfold substList; exact RatStarPoly.eval_subst _ y p

theorem computable_substList : _root_.Computable₂ substList := by
  have hget : Primrec₂ (fun (L : List (RatStarPoly ℕ)) (v : ℕ) ↦ L.getD v []) :=
    (Primrec.list_getD []).comp Primrec.fst Primrec.snd
  have hmon : _root_.Computable₂
      fun (L : List (RatStarPoly ℕ)) (m : RatStarMonom ℕ) ↦
        m.foldr (fun lit mAcc ↦
          RatStarPoly.mul
            (if lit.2 then RatStarPoly.starPoly (L.getD lit.1 []) else L.getD lit.1 []) mAcc)
          (RatStarPoly.one ℕ) := by
    let X := (List (RatStarPoly ℕ) × RatStarMonom ℕ) × ((ℕ × Bool) × RatStarPoly ℕ)
    have hL_v : _root_.Computable (fun x : X ↦ x.1.1.getD x.2.1.1 []) :=
      hget.to_comp.comp (_root_.Computable.fst.comp _root_.Computable.fst)
        (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
    have hb : _root_.Computable (fun x : X ↦ x.2.1.2) :=
      _root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)
    have hlitP : _root_.Computable (fun x : X ↦
        if x.2.1.2 then RatStarPoly.starPoly (x.1.1.getD x.2.1.1 [])
        else x.1.1.getD x.2.1.1 []) :=
      (_root_.Computable.cond hb (RatStarPoly.computable_starPoly.comp hL_v) hL_v).of_eq
        fun x ↦ by cases x.2.1.2 <;> rfl
    have hstep : _root_.Computable (fun x : X ↦
        RatStarPoly.mul
          (if x.2.1.2 then RatStarPoly.starPoly (x.1.1.getD x.2.1.1 [])
           else x.1.1.getD x.2.1.1 []) x.2.2) :=
      RatStarPoly.computable_mul.comp hlitP
        (_root_.Computable.snd.comp _root_.Computable.snd)
    exact _root_.Computable.to₂ <|
      computable_list_foldr _root_.Computable.snd (_root_.Computable.const (RatStarPoly.one ℕ))
        (_root_.Computable.to₂ hstep)
  let Y := (List (RatStarPoly ℕ) × RatStarPoly ℕ) ×
    ((GaussianRat × RatStarMonom ℕ) × RatStarPoly ℕ)
  have hstepY : _root_.Computable (fun y : Y ↦
      RatStarPoly.add
        (RatStarPoly.smul y.2.1.1
          (y.2.1.2.foldr (fun lit mAcc ↦
            RatStarPoly.mul
              (if lit.2 then RatStarPoly.starPoly (y.1.1.getD lit.1 [])
               else y.1.1.getD lit.1 []) mAcc)
            (RatStarPoly.one ℕ)))
        y.2.2) :=
    RatStarPoly.computable_add.comp
      (RatStarPoly.computable_smul.comp
        (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
        (hmon.comp (_root_.Computable.fst.comp _root_.Computable.fst)
          (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))))
      (_root_.Computable.snd.comp _root_.Computable.snd)
  have hmain : _root_.Computable (fun p : List (RatStarPoly ℕ) × RatStarPoly ℕ ↦
      substList p.1 p.2) :=
    (computable_list_foldr _root_.Computable.snd (_root_.Computable.const ([] : RatStarPoly ℕ))
      (_root_.Computable.to₂ hstepY)).of_eq fun ⟨L, p⟩ ↦ by
        dsimp only
        rw [substList_eq_subst]
        exact (RatStarPoly.subst_eq_foldr (fun v ↦ L.getD v []) p).symm
  exact _root_.Computable.to₂ hmain

/-- Computability of `RatStarPoly.lipschitzConst` wrapped in `RatCode`. -/
theorem computable_lipschitzConst :
    _root_.Computable₂ (fun (M : ℕ) (p : RatStarPoly ℕ) ↦ (⟨p.lipschitzConst M⟩ : RatCode)) := by
  have hl1 : _root_.Computable (fun z : GaussianRat ↦ (⟨z.l1Bound⟩ : RatCode)) :=
    (RatCode.computable_add.comp
      (RatCode.computable_abs.comp GaussianRat.computable_reCode)
      (RatCode.computable_abs.comp GaussianRat.computable_imCode)).of_eq fun z ↦ by
        ext; exact (GaussianRat.l1Bound_eq z).symm
  have hpow : _root_.Computable₂ (fun (b e : ℕ) ↦ (⟨((b : ℚ) ^ e)⟩ : RatCode)) := by
    have hstepP : _root_.Computable (fun x : (ℕ × ℕ) × (ℕ × RatCode) ↦
        (⟨(x.1.1 : ℚ) * x.2.2.val⟩ : RatCode)) :=
      RatCode.computable_mul.comp
        (RatCode.computable_ofNat.comp (_root_.Computable.fst.comp _root_.Computable.fst))
        (_root_.Computable.snd.comp _root_.Computable.snd)
    have hpow_main : _root_.Computable (fun p : ℕ × ℕ ↦ (⟨((p.1 : ℚ) ^ p.2)⟩ : RatCode)) := by
      refine (_root_.Computable.nat_rec _root_.Computable.snd
        (_root_.Computable.const (⟨1⟩ : RatCode))
        (_root_.Computable.to₂ hstepP)).of_eq fun ⟨b, e⟩ ↦ ?_
      ext
      induction e with
      | zero => simp
      | succ e ih => simp [pow_succ', ih]
    exact _root_.Computable.to₂ hpow_main
  let X := (ℕ × RatStarPoly ℕ) × ((GaussianRat × RatStarMonom ℕ) × RatCode)
  have hstepL : _root_.Computable (fun x : X ↦
      (⟨(x.2.1.1.l1Bound * (x.2.1.2.length : ℚ)) * ((x.1.1 + 1 : ℕ) : ℚ) ^ x.2.1.2.length +
        x.2.2.val⟩ : RatCode)) := by
    have hM1 : _root_.Computable (fun x : X ↦ x.1.1 + 1) :=
      (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).to_comp
    have hlen : _root_.Computable (fun x : X ↦ x.2.1.2.length) :=
      (Primrec.list_length.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to_comp
    have hc : _root_.Computable (fun x : X ↦ (⟨x.2.1.1.l1Bound⟩ : RatCode)) :=
      hl1.comp (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
    have hterm := RatCode.computable_mul.comp
      (RatCode.computable_mul.comp hc (RatCode.computable_ofNat.comp hlen))
      (hpow.comp hM1 hlen)
    exact RatCode.computable_add.comp hterm (_root_.Computable.snd.comp _root_.Computable.snd)
  have hmain : _root_.Computable (fun u : ℕ × RatStarPoly ℕ ↦
      (⟨u.2.lipschitzConst u.1⟩ : RatCode)) := by
    refine (computable_list_foldr _root_.Computable.snd (_root_.Computable.const (⟨0⟩ : RatCode))
      (_root_.Computable.to₂ hstepL)).of_eq fun ⟨M, p⟩ ↦ ?_
    dsimp only
    induction p with
    | nil => rw [List.foldr_nil, RatStarPoly.lipschitzConst_nil]
    | cons hd tl ih =>
      rw [List.foldr_cons, RatStarPoly.lipschitzConst_cons, ih]
  exact _root_.Computable.to₂ hmain

/-- Explicit computable binary exponent `d = lipExponent M p target` guaranteeing
`‖eval u p - eval v p‖ < 2 ^ (-target)` whenever `‖u i‖, ‖v i‖ ≤ M + 1` and
`‖u i - v i‖ ≤ 2 ^ (-d)`. -/
def lipExponent {ι : Type*} (M : ℕ) (p : RatStarPoly ι) (target : ℕ) : ℕ :=
  (⟨p.lipschitzConst M⟩ : RatCode).posPart + 1 + target

theorem computable_lipExponent :
    _root_.Computable fun x : (ℕ × RatStarPoly ℕ) × ℕ ↦ lipExponent x.1.1 x.1.2 x.2 := by
  have hpos : _root_.Computable fun x : (ℕ × RatStarPoly ℕ) × ℕ ↦
      (⟨x.1.2.lipschitzConst x.1.1⟩ : RatCode).posPart :=
    (Primrec.fst.comp RatCode.primrec_parts).to_comp.comp
      (computable_lipschitzConst.comp
        (_root_.Computable.fst.comp _root_.Computable.fst)
        (_root_.Computable.snd.comp _root_.Computable.fst))
  exact (Primrec.nat_add.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to_comp.comp
    (_root_.Computable.pair hpos _root_.Computable.snd)

theorem lipschitzConst_mul_twoPow_lipExponent_lt {ι : Type*} (M : ℕ) (p : RatStarPoly ι)
    (target : ℕ) :
    (p.lipschitzConst M : ℝ) * (2 : ℝ) ^ (-(lipExponent M p target : ℤ)) <
      (2 : ℝ) ^ (-(target : ℤ)) := by
  let Lc : RatCode := ⟨p.lipschitzConst M⟩
  have hLc_lt : (p.lipschitzConst M : ℝ) < (2 : ℝ) ^ (Lc.posPart + 1) := by
    have hval : (p.lipschitzConst M : ℝ) =
        ((Lc.posPart : ℝ) - (Lc.negPart : ℝ)) / (Lc.den : ℝ) := by
      have hq := Lc.val_eq_div
      exact_mod_cast hq
    have hden1 : (1 : ℝ) ≤ (Lc.den : ℝ) := by exact_mod_cast Lc.den_pos
    have hle_pos : ((Lc.posPart : ℝ) - (Lc.negPart : ℝ)) / (Lc.den : ℝ) ≤ (Lc.posPart : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hneg0 : (0 : ℝ) ≤ (Lc.negPart : ℝ) := Nat.cast_nonneg _
      have hpos0 : (0 : ℝ) ≤ (Lc.posPart : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlt_pow : (Lc.posPart : ℝ) < (2 : ℝ) ^ (Lc.posPart + 1) := by
      have h1 : (Lc.posPart : ℝ) < (Lc.posPart + 1 : ℝ) := by linarith
      have h2 : ((Lc.posPart + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Lc.posPart + 1) := by
        exact_mod_cast Nat.lt_two_pow_self (n := Lc.posPart + 1)
      push_cast at h2
      linarith
    linarith
  dsimp [lipExponent]
  change (p.lipschitzConst M : ℝ) * (2 : ℝ) ^ (-((Lc.posPart + 1 + target : ℕ) : ℤ)) <
    (2 : ℝ) ^ (-(target : ℤ))
  calc
    (p.lipschitzConst M : ℝ) * (2 : ℝ) ^ (-((Lc.posPart + 1 + target : ℕ) : ℤ))
        < (2 : ℝ) ^ (Lc.posPart + 1) * (2 : ℝ) ^ (-((Lc.posPart + 1 + target : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right hLc_lt (by positivity)
    _ = (2 : ℝ) ^ (-(target : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (Lc.posPart + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      omega

theorem norm_eval_sub_lt_of_lipExponent {ι A : Type*} [CStarAlgebra A] (M : ℕ)
    (p : RatStarPoly ι) (target : ℕ) (u v : ι → A)
    (hu : ∀ i, ‖u i‖ ≤ (M + 1 : ℝ)) (hv : ∀ i, ‖v i‖ ≤ (M + 1 : ℝ))
    (huv : ∀ i, ‖u i - v i‖ ≤ (2 : ℝ) ^ (-(lipExponent M p target : ℤ))) :
    ‖p.eval u - p.eval v‖ < (2 : ℝ) ^ (-(target : ℤ)) :=
  (p.norm_eval_sub_le_lipschitzConst M u v hu hv (by positivity) huv).trans_lt
    (lipschitzConst_mul_twoPow_lipExponent_lt M p target)

end TruncationAndLipschitzHelpers

section LemmaRobust

/-- Integer upper bound `M` with `(P.bounds k).toReal + 1 ≤ (M + 1 : ℝ)` for all `k : Fin l`. -/
def maxBoundNat {l m : ℕ} (P : FiniteCEPresentation l m) : ℕ :=
  1 + ((List.finRange l).map fun k ↦ (P.bounds k).num).sum

theorem bounds_add_one_le_maxBoundNat {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) :
    (P.bounds k).toReal + 1 ≤ (maxBoundNat P + 1 : ℝ) := by
  have hle_num : (P.bounds k).toReal ≤ ((P.bounds k).num : ℝ) := (P.bounds k).toReal_le_num
  have hnum_le_sum : (P.bounds k).num ≤ ((List.finRange l).map fun j ↦ (P.bounds j).num).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange k))
  have hcast : ((P.bounds k).num : ℝ) ≤
      (((List.finRange l).map fun j ↦ (P.bounds j).num).sum : ℝ) := by exact_mod_cast hnum_le_sum
  dsimp [maxBoundNat]
  rw [Nat.cast_add, Nat.cast_one]
  linarith


end LemmaRobust

end Papers.arxiv_2303_02301
