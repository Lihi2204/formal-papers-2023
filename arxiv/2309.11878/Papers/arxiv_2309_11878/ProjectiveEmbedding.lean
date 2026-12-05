module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Zaare-Nahandi, "The image of the
   Veronese mapping is a determinantal variety; an elementary proof", arXiv:2309.11878 (v2),
   https://arxiv.org/abs/2309.11878v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Papers.arxiv_2309_11878.DeterminantalVariety

/-!
# Projective Zariski Topology and Homeomorphism $\mathbb{P}^n \simeq_t W$

This module equips projective spaces $\mathbb{P}(K^\kappa)$ with the classical projective
Zariski topology `projZariskiTopology` (matching `affineZariskiTopology` via standard affine
charts), proves that the determinantal locus $W = \mathbb{V}(I_2(M)) \subset \mathbb{P}^N$ is
Zariski-closed, and proves that $\nu_d : \mathbb{P}^n \to W$ and its patched inverse
$\varphi : W \to \mathbb{P}^n$ form a Zariski homeomorphism, hence $\mathrm{Im}(\nu_d) = W$ is
Zariski-closed and $\nu_d$ is a closed map.

## Main declarations

- `projZariskiTopology`, `isClosed_projZariski_iff`, `isClosed_projZariski_zeroLocus`,
  `isOpen_projZariski_iff`: projective Zariski topology via zero loci of homogeneous polynomials.
- `isClosed_projZariski_veroneseDeterminantalVariety`, `isOpen_projZariski_affineOpen`,
  `isOpen_subtype_veroneseChartOpen`, `affineChartHomeomorphZariski`: closedness of $W$,
  openness of standard charts, and gluing from `affineZariskiTopology`.
- `continuous_veroneseMap_projZariski`, `continuous_veroneseLocalInverseProj_affineOpen`,
  `continuous_veroneseInverseRestrict_projZariski`, `veroneseHomeomorphZariski`,
  `isClosedMap_veroneseMap_projZariski`, `isClosed_projZariski_range_veroneseMap`: Zariski
  homeomorphism $\mathbb{P}^n \simeq_t W$, closed-map property, and Zariski-closed image.

## Source correspondence

- `main.tex` (`arXiv:2309.11878v2`), Section 2, Theorem
  (`W = Im(\nu_d)` and imbedding/homeomorphism onto the projective variety $W$) and Remark 1
  (`Im(\nu_d)` is closed).
-/

public section

open Finset MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2309_11878

universe u v

/-! ### Projective Zariski topology and closedness of $W = \mathbb{V}(I_2(M))$ -/

section ProjectiveZariski

private def projClosedSets (K : Type u) [Field K] (κ : Type v) : Set (Set (ℙ K (κ → K))) :=
  {S | ∃ H : Set (MvPolynomial κ K),
    (∀ f ∈ H, ∃ d : ℕ, f.IsHomogeneous d) ∧
    Projectivization.zeroLocus (Subtype.val : H → MvPolynomial κ K) = S}

private lemma mem_zeroLocus_singleton_iff_eval_rep {K κ : Type*} [Field K]
    {f : MvPolynomial κ K} {d : ℕ} (hf : f.IsHomogeneous d) (L : ℙ K (κ → K)) :
    (∀ v ∈ L.submodule, eval v f = 0) ↔ eval L.rep f = 0 := by
  have h := Projectivization.mem_zeroLocus_iff_eval_rep (p := fun _ : Unit ↦ f) (d := fun _ ↦ d)
    (fun _ ↦ hf) L
  simpa [Projectivization.mem_zeroLocus_iff] using h

private lemma projClosedSets_empty (K : Type u) [Field K] (κ : Type v) :
    (∅ : Set (ℙ K (κ → K))) ∈ projClosedSets K κ := by
  refine ⟨{(1 : MvPolynomial κ K)}, ?_, ?_⟩
  · rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, by simpa using isHomogeneous_C κ (1 : K)⟩
  · ext L
    simp only [Projectivization.mem_zeroLocus_iff, Subtype.forall, Set.mem_singleton_iff,
      forall_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨L.rep, ?_, by simp⟩
    have h := Submodule.mem_span_singleton_self (R := K) L.rep
    rw [← Projectivization.submodule_mk L.rep L.rep_ne_zero, L.mk_rep] at h
    exact h

private lemma projClosedSets_sInter (K : Type u) [Field K] (κ : Type v)
    (T : Set (Set (ℙ K (κ → K)))) (hT : ∀ S ∈ T, S ∈ projClosedSets K κ) :
    ⋂₀ T ∈ projClosedSets K κ := by
  classical
  choose H hHdeg hHeq using fun S : T ↦ hT S.1 S.2
  refine ⟨⋃ S : T, H S, ?_, ?_⟩
  · rintro f hf
    rw [Set.mem_iUnion] at hf
    obtain ⟨S, hS⟩ := hf
    exact hHdeg S f hS
  · ext L
    simp only [Projectivization.mem_zeroLocus_iff, Subtype.forall, Set.mem_iUnion,
      forall_exists_index, Set.mem_sInter]
    constructor
    · intro h S hS
      have hEq := hHeq ⟨S, hS⟩
      dsimp only at hEq
      rw [← hEq, Projectivization.mem_zeroLocus_iff]
      intro ⟨f, hf⟩ v hv
      exact h f S hS hf v hv
    · intro h f S hS hf v hv
      have hL := h S hS
      have hEq := hHeq ⟨S, hS⟩
      dsimp only at hEq
      rw [← hEq, Projectivization.mem_zeroLocus_iff] at hL
      exact hL ⟨f, hf⟩ v hv

private lemma projClosedSets_union (K : Type u) [Field K] (κ : Type v)
    {S₁ S₂ : Set (ℙ K (κ → K))} (h₁ : S₁ ∈ projClosedSets K κ) (h₂ : S₂ ∈ projClosedSets K κ) :
    S₁ ∪ S₂ ∈ projClosedSets K κ := by
  obtain ⟨H₁, hdeg₁, rfl⟩ := h₁
  obtain ⟨H₂, hdeg₂, rfl⟩ := h₂
  refine ⟨{h | ∃ f ∈ H₁, ∃ g ∈ H₂, h = f * g}, ?_, ?_⟩
  · rintro h ⟨f, hf, g, hg, rfl⟩
    obtain ⟨d₁, hd₁⟩ := hdeg₁ f hf
    obtain ⟨d₂, hd₂⟩ := hdeg₂ g hg
    exact ⟨d₁ + d₂, hd₁.mul hd₂⟩
  · ext L
    simp only [Projectivization.mem_zeroLocus_iff, Subtype.forall, Set.mem_ofPred_eq,
      forall_exists_index, and_imp, Set.mem_union]
    constructor
    · intro hmul
      by_cases hL₁ : ∀ f ∈ H₁, ∀ v ∈ L.submodule, eval v f = 0
      · exact Or.inl hL₁
      · refine Or.inr fun g hg v hv ↦ ?_
        push Not at hL₁
        obtain ⟨f, hf, w, hw, hfw⟩ := hL₁
        obtain ⟨d₁, hd₁⟩ := hdeg₁ f hf
        obtain ⟨d₂, hd₂⟩ := hdeg₂ g hg
        have hf_rep : eval L.rep f ≠ 0 := fun h0 ↦
          hfw ((mem_zeroLocus_singleton_iff_eval_rep hd₁ L).mpr h0 w hw)
        have hLrep : L.rep ∈ L.submodule := by
          have h := Submodule.mem_span_singleton_self (R := K) L.rep
          rw [← Projectivization.submodule_mk L.rep L.rep_ne_zero, L.mk_rep] at h
          exact h
        have hm := hmul (f * g) f hf g hg rfl L.rep hLrep
        rw [map_mul, mul_eq_zero] at hm
        have hg_rep : eval L.rep g = 0 := hm.resolve_left hf_rep
        exact (mem_zeroLocus_singleton_iff_eval_rep hd₂ L).mpr hg_rep v hv
    · rintro (hL₁ | hL₂) _ f hf g hg rfl v hv
      · rw [map_mul, hL₁ f hf v hv, zero_mul]
      · rw [map_mul, hL₂ g hg v hv, mul_zero]

/-- The classical projective Zariski topology on $\mathbb{P}(K^\kappa)$, whose closed sets are
common projective zero loci of sets of homogeneous multivariate polynomials. Intentionally marked
`@[instance_reducible]` rather than a global `instance` to match `affineZariskiTopology`. -/
@[instance_reducible]
noncomputable def projZariskiTopology (K : Type u) [Field K] (κ : Type v) :
    TopologicalSpace (ℙ K (κ → K)) :=
  TopologicalSpace.ofClosed (projClosedSets K κ)
    (projClosedSets_empty K κ)
    (projClosedSets_sInter K κ)
    (fun _ h₁ _ h₂ ↦ projClosedSets_union K κ h₁ h₂)

section GeneralTopology

variable {K : Type u} [Field K] {κ : Type v}

/-- A subset of $\mathbb{P}(K^\kappa)$ is closed for `projZariskiTopology` if and only if it is
the projective zero locus of a set of homogeneous polynomials. -/
theorem isClosed_projZariski_iff {S : Set (ℙ K (κ → K))} :
    @IsClosed (ℙ K (κ → K)) (projZariskiTopology K κ) S ↔
      ∃ H : Set (MvPolynomial κ K),
        (∀ f ∈ H, ∃ d : ℕ, f.IsHomogeneous d) ∧
        Projectivization.zeroLocus (Subtype.val : H → MvPolynomial κ K) = S := by
  let _ : TopologicalSpace (ℙ K (κ → K)) := projZariskiTopology K κ
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ projClosedSets K κ ↔ _
  rw [compl_compl]
  rfl

/-- Every projective zero locus of a family of homogeneous polynomials is closed in
`projZariskiTopology`. -/
theorem isClosed_projZariski_zeroLocus {ι : Type*} (p : ι → MvPolynomial κ K)
    (hp : ∀ i, ∃ d : ℕ, (p i).IsHomogeneous d) :
    @IsClosed (ℙ K (κ → K)) (projZariskiTopology K κ) (Projectivization.zeroLocus p) := by
  refine isClosed_projZariski_iff.mpr ⟨Set.range p, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hp i
  · ext L
    simp [Projectivization.mem_zeroLocus_iff]

/-- A subset of $\mathbb{P}(K^\kappa)$ is open for `projZariskiTopology` if and only if its
complement is the projective zero locus of a set of homogeneous polynomials. -/
theorem isOpen_projZariski_iff {U : Set (ℙ K (κ → K))} :
    @IsOpen (ℙ K (κ → K)) (projZariskiTopology K κ) U ↔
      ∃ H : Set (MvPolynomial κ K),
        (∀ f ∈ H, ∃ d : ℕ, f.IsHomogeneous d) ∧
        Projectivization.zeroLocus (Subtype.val : H → MvPolynomial κ K) = Uᶜ := by
  let _ : TopologicalSpace (ℙ K (κ → K)) := projZariskiTopology K κ
  rw [← isClosed_compl_iff, isClosed_projZariski_iff]

/-- Every standard affine open `Projectivization.affineOpen i` is open in `projZariskiTopology`. -/
theorem isOpen_projZariski_affineOpen (i : κ) :
    @IsOpen (ℙ K (κ → K)) (projZariskiTopology K κ) (Projectivization.affineOpen i) := by
  let _ : TopologicalSpace (ℙ K (κ → K)) := projZariskiTopology K κ
  rw [← isClosed_compl_iff]
  have hcomp : (Projectivization.affineOpen (K := K) i)ᶜ =
      Projectivization.zeroLocus (fun _ : Unit ↦ MvPolynomial.X i) := by
    ext L
    induction L using Projectivization.ind with | h v hv =>
    rw [Set.mem_compl_iff, Projectivization.mk_mem_affineOpen_iff, not_not,
      Projectivization.mk_mem_zeroLocus_iff (d := fun _ ↦ 1) (fun _ ↦ isHomogeneous_X K i)]
    simp
  rw [hcomp]
  exact isClosed_projZariski_zeroLocus _ fun _ ↦ ⟨1, isHomogeneous_X K i⟩

end GeneralTopology

/-- The determinantal variety $W = \mathbb{V}(I_2(M)) \subset \mathbb{P}^N$ is Zariski-closed. -/
theorem isClosed_projZariski_veroneseDeterminantalVariety (K : Type u) [Field K] (n d : ℕ)
    [NeZero d] :
    @IsClosed (ℙ K (Fin (veroneseAmbientDim n d) → K))
      (projZariskiTopology K (Fin (veroneseAmbientDim n d)))
      (veroneseDeterminantalVariety K n d) := by
  rw [veroneseDeterminantalVariety_def]
  exact isClosed_projZariski_zeroLocus _ fun p ↦
    ⟨2, isHomogeneous_veroneseTwoMinor K n d p.1 p.2⟩

/-- Each chart open $W_i = W \cap \{z_{d e_i} \ne 0\}$ is open in the subspace Zariski topology
on $W$. -/
theorem isOpen_subtype_veroneseChartOpen (K : Type u) [Field K] (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) :
    let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
      projZariskiTopology K (Fin (veroneseAmbientDim n d))
    IsOpen (Subtype.val ⁻¹' veroneseChartOpen K n d i :
      Set (veroneseDeterminantalVariety K n d)) := by
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  have hpre :
      (Subtype.val ⁻¹' veroneseChartOpen K n d i :
        Set (veroneseDeterminantalVariety K n d)) =
      Subtype.val ⁻¹' Projectivization.affineOpen (purePowerCoordIndex n d i) := by
    ext ⟨Q, hQ⟩
    simp only [Set.mem_preimage, veroneseChartOpen_def, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQ, h⟩⟩
  rw [hpre]
  exact (isOpen_projZariski_affineOpen (purePowerCoordIndex n d i)).preimage continuous_subtype_val

/-- The standard affine chart `Projectivization.affineChart i` restricts to a Zariski
homeomorphism `affineOpen i ≃ₜ (Fin n → K)` between the standard affine open of
`projZariskiTopology` and `affineZariskiTopology`. -/
noncomputable def affineChartHomeomorphZariski (K : Type u) [Field K] (n : ℕ)
    (i : Fin (n + 1)) :
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
    (Projectivization.affineOpen (K := K) i) ≃ₜ (Fin n → K) := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  let toFun : Projectivization.affineOpen (K := K) i → Fin n → K :=
    fun Q ↦ Projectivization.affineChart i Q.1
  let invFun : (Fin n → K) → Projectivization.affineOpen (K := K) i :=
    fun z ↦ ⟨(Projectivization.affineChart i).symm z, by
      rw [← Projectivization.affineChart_source]
      exact (Projectivization.affineChart i).map_target (by
        rw [Projectivization.affineChart_target]
        exact Set.mem_univ z)⟩
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨I, rfl⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.mp hS
    let H : Set (MvPolynomial (Fin (n + 1)) K) :=
      {q | (∃ m : ℕ, q.IsHomogeneous m) ∧ TauCeti.dehomogenize i q ∈ I}
    have hpre : toFun ⁻¹' MvPolynomial.zeroLocus K I =
        Subtype.val ⁻¹'
          Projectivization.zeroLocus (Subtype.val : H → MvPolynomial (Fin (n + 1)) K) := by
      ext ⟨Q, hQ⟩
      simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
        Projectivization.mem_zeroLocus_iff, Subtype.forall, toFun]
      constructor
      · intro h q ⟨⟨m, hm⟩, hqI⟩
        have hmem := (Projectivization.mem_zeroLocus_iff_eval_affineChart (p := fun _ : Unit ↦ q)
          (d := fun _ ↦ m) (fun _ ↦ hm) hQ).mpr (fun _ ↦ h _ hqI)
        simpa [Projectivization.mem_zeroLocus_iff] using hmem
      · intro h p hp
        let N := MvPolynomial.totalDegree p
        obtain ⟨q, hq_hom, hq_eq⟩ :=
          TauCeti.exists_isHomogeneous_dehomogenize_eq (R := K) i (le_rfl (a := N))
        have hmem := h q ⟨⟨N, hq_hom⟩, by rwa [hq_eq]⟩
        have heval := (Projectivization.mem_zeroLocus_iff_eval_affineChart
          (p := fun _ : Unit ↦ q) (d := fun _ ↦ N) (fun _ ↦ hq_hom) hQ).mp
          (by simpa [Projectivization.mem_zeroLocus_iff] using hmem) ()
        simpa [hq_eq] using heval
    rw [hpre]
    exact (isClosed_projZariski_zeroLocus _ fun q ↦ q.2.1).preimage continuous_subtype_val
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨H, hdeg, rfl⟩ := isClosed_projZariski_iff.mp hS
    have hpre :
        ((fun z : Fin n → K ↦ (Projectivization.affineChart i).symm z) ⁻¹'
          Projectivization.zeroLocus (Subtype.val : H → MvPolynomial (Fin (n + 1)) K)) =
        MvPolynomial.zeroLocus K (Ideal.span (TauCeti.dehomogenize i '' H)) := by
      ext z
      rw [Set.mem_preimage, Projectivization.affineChart_symm_apply]
      choose d hd using fun q : H ↦ hdeg q.1 q.2
      rw [Projectivization.mk_insertNth_mem_zeroLocus_iff hd]
      constructor
      · intro h f hf
        have hker : Ideal.span (TauCeti.dehomogenize i '' H) ≤ RingHom.ker (eval z) := by
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨q, hq, rfl⟩
          exact h ⟨q, hq⟩
        exact hker hf
      · intro h q
        exact h (TauCeti.dehomogenize i q.1) (Ideal.subset_span ⟨q.1, q.2, rfl⟩)
    rw [hpre]
    exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨Q, hQ⟩ ↦ Subtype.ext ((Projectivization.affineChart i).left_inv
        (by rw [Projectivization.affineChart_source]; exact hQ))
      right_inv := fun z ↦ (Projectivization.affineChart i).right_inv
        (by rw [Projectivization.affineChart_target]; exact Set.mem_univ z)
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

end ProjectiveZariski

/-! ### Zariski homeomorphism $\mathbb{P}^n \simeq_t W$ and closedness of $\mathrm{Im}(\nu_d)$ -/

section ZariskiHomeomorph

variable (K : Type u) [Field K] (n d : ℕ)

/-- The Veronese map $\nu_d : \mathbb{P}^n \to \mathbb{P}^N$ is continuous with respect to
`projZariskiTopology`. -/
theorem continuous_veroneseMap_projZariski :
    @Continuous (ℙ K (Fin (n + 1) → K)) (ℙ K (Fin (veroneseAmbientDim n d) → K))
      (projZariskiTopology K (Fin (n + 1)))
      (projZariskiTopology K (Fin (veroneseAmbientDim n d)))
      (veroneseMap K n d) := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  rw [continuous_iff_isClosed]
  intro S hS
  obtain ⟨H, hdeg, rfl⟩ := isClosed_projZariski_iff.mp hS
  let pull : MvPolynomial (Fin (veroneseAmbientDim n d)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    aeval (veroneseDescMonomials d MvPolynomial.X)
  have hdeg_hom : ∀ (g : MvPolynomial (Fin (veroneseAmbientDim n d)) K) (m : ℕ),
      g.IsHomogeneous m → (pull g).IsHomogeneous (d * m) := fun g m hm ↦ by
    refine hm.aeval _ fun k ↦ ?_
    rw [veroneseDescMonomials_apply]
    convert MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun r ↦ MvPolynomial.X (R := K) r ^ veroneseDescExponent n d k r)
      (veroneseDescExponent n d k) (fun r _ ↦ MvPolynomial.isHomogeneous_X_pow r _)
    exact (sum_veroneseDescExponent d k).symm
  have hpre :
      veroneseMap K n d ⁻¹'
          Projectivization.zeroLocus (Subtype.val : H → MvPolynomial _ K) =
        Projectivization.zeroLocus (fun g : H ↦ pull g.1) := by
    ext P
    induction P using Projectivization.ind with | h x hx =>
    choose m hm using fun g : H ↦ hdeg g.1 g.2
    have hdeg_pull : ∀ g : H, (pull g.1).IsHomogeneous (d * m g) :=
      fun g ↦ hdeg_hom g.1 (m g) (hm g)
    rw [Set.mem_preimage, veroneseMap_mk, Projectivization.mk_mem_zeroLocus_iff hm,
      Projectivization.mk_mem_zeroLocus_iff hdeg_pull]
    refine forall_congr' fun g ↦ ?_
    have heval : eval x (pull g.1) = eval (veroneseDescMonomials d x) g.1 := by
      have hring : (eval x).comp pull.toRingHom = eval (veroneseDescMonomials d x) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [pull]
        · intro k; simp [pull, veroneseDescMonomials_apply]
      exact RingHom.congr_fun hring g.1
    rw [heval]
  rw [hpre]
  exact isClosed_projZariski_zeroLocus _ fun g ↦
    let ⟨m, hm⟩ := hdeg g.1 g.2; ⟨d * m, hdeg_hom g.1 m hm⟩

variable [NeZero d]

/-- Each local inverse $\varphi_i$ is continuous on `affineOpen (purePowerCoordIndex n d i)` with
respect to `projZariskiTopology`. -/
theorem continuous_veroneseLocalInverseProj_affineOpen (i : Fin (n + 1)) :
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
      projZariskiTopology K (Fin (veroneseAmbientDim n d))
    Continuous fun Q : Projectivization.affineOpen (K := K) (purePowerCoordIndex n d i) ↦
      veroneseLocalInverseProj K n d i Q.1 := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  rw [continuous_iff_isClosed]
  intro S hS
  obtain ⟨H, hdeg, rfl⟩ := isClosed_projZariski_iff.mp hS
  let pull : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (veroneseAmbientDim n d)) K :=
    aeval fun r ↦ MvPolynomial.X (veroneseMatrixIndex n d r (purePowerCol n d i))
  have hpre :
      (fun Q : Projectivization.affineOpen (K := K) (purePowerCoordIndex n d i) ↦
          veroneseLocalInverseProj K n d i Q.1) ⁻¹'
        Projectivization.zeroLocus (Subtype.val : H → MvPolynomial (Fin (n + 1)) K) =
      Subtype.val ⁻¹' Projectivization.zeroLocus (fun g : H ↦ pull g.1) := by
    ext ⟨Q, hQ⟩
    induction Q using Projectivization.ind with | h z hz =>
    have hzi : z (purePowerCoordIndex n d i) ≠ 0 :=
      (Projectivization.mk_mem_affineOpen_iff (purePowerCoordIndex n d i) z hz).mp hQ
    choose m hm using fun g : H ↦ hdeg g.1 g.2
    have hdeg_pull : ∀ g : H, (pull g.1).IsHomogeneous (1 * m g) := fun g ↦
      (hm g).aeval _ fun _ ↦ isHomogeneous_X K _
    rw [Set.mem_preimage, Set.mem_preimage, veroneseLocalInverseProj_mk_of_ne_zero K n d i z hz hzi,
      Projectivization.mk_mem_zeroLocus_iff hm, Projectivization.mk_mem_zeroLocus_iff hdeg_pull]
    refine forall_congr' fun g ↦ ?_
    have heval : eval z (pull g.1) = eval (veroneseColLinearMap K n d i z) g.1 := by
      have hring : (eval z).comp pull.toRingHom = eval (veroneseColLinearMap K n d i z) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [pull]
        · intro r; simp [pull, veroneseColLinearMap_apply]
      exact RingHom.congr_fun hring g.1
    rw [heval]
  rw [hpre]
  refine (isClosed_projZariski_zeroLocus _ fun g ↦ ?_).preimage continuous_subtype_val
  obtain ⟨m, hm⟩ := hdeg g.1 g.2
  exact ⟨1 * m, hm.aeval _ fun _ ↦ isHomogeneous_X K _⟩

/-- The global patched inverse $\varphi : W \to \mathbb{P}^n$ is Zariski-continuous. -/
theorem continuous_veroneseInverseRestrict_projZariski :
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
      projZariskiTopology K (Fin (veroneseAmbientDim n d))
    Continuous fun Q : veroneseDeterminantalVariety K n d ↦ veroneseInverseMap K n d Q.1 := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  rw [continuous_def]
  intro U hU
  let φ : veroneseDeterminantalVariety K n d → ℙ K (Fin (n + 1) → K) :=
    fun Q ↦ veroneseInverseMap K n d Q.1
  let W_i (i : Fin (n + 1)) : Set (veroneseDeterminantalVariety K n d) :=
    Subtype.val ⁻¹' veroneseChartOpen K n d i
  have hcov : φ ⁻¹' U = ⋃ i : Fin (n + 1), (φ ⁻¹' U) ∩ W_i i := by
    ext ⟨Q, hQ⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, W_i, veroneseChartOpen_def]
    exact ⟨fun h ↦ let ⟨i, hi⟩ :=
        exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ
      ⟨i, h, hQ, hi⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [hcov]
  refine isOpen_iUnion fun i ↦ ?_
  have hOpen_Wi : IsOpen (W_i i) := isOpen_subtype_veroneseChartOpen K n d i
  let g_i : W_i i → ℙ K (Fin (n + 1) → K) := fun Q ↦ veroneseLocalInverseProj K n d i Q.1.1
  have hcont_gi : Continuous g_i :=
    (continuous_veroneseLocalInverseProj_affineOpen K n d i).comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun Q ↦ by
        have h := Q.2
        rw [Set.mem_preimage, veroneseChartOpen_def] at h
        exact h.2)
  have himg :
      (Subtype.val '' (g_i ⁻¹' U) : Set (veroneseDeterminantalVariety K n d)) =
      (φ ⁻¹' U) ∩ W_i i := by
    ext ⟨Q, hQ⟩
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
      exists_and_right, exists_eq_right, φ, g_i]
    constructor
    · rintro ⟨hQi, hmem⟩
      rw [veroneseInverseMap_eq_of_mem_veroneseChartOpen K n d i hQi]
      exact ⟨hmem, hQi⟩
    · rintro ⟨hmem, hQi⟩
      refine ⟨hQi, ?_⟩
      rwa [← veroneseInverseMap_eq_of_mem_veroneseChartOpen K n d i hQi]
  rw [← himg]
  exact hOpen_Wi.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hcont_gi)

/-- The Veronese mapping induces a Zariski homeomorphism $\mathbb{P}^n \simeq_t W$. -/
noncomputable def veroneseHomeomorphZariski :
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
      projZariskiTopology K (Fin (veroneseAmbientDim n d))
    ℙ K (Fin (n + 1) → K) ≃ₜ veroneseDeterminantalVariety K n d :=
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  { toFun := fun P ↦ ⟨veroneseMap K n d P,
      range_veroneseMap_subset_veroneseDeterminantalVariety K n d ⟨P, rfl⟩⟩
    invFun := fun Q ↦ veroneseInverseMap K n d Q.1
    left_inv := veroneseInverseMap_comp_veroneseMap K n d
    right_inv := fun Q ↦ Subtype.ext (veroneseMap_comp_veroneseInverseMap K n d Q.2)
    continuous_toFun :=
      (continuous_veroneseMap_projZariski K n d).subtype_mk _
    continuous_invFun := continuous_veroneseInverseRestrict_projZariski K n d }

/-- As a homeomorphism onto the Zariski-closed variety $W$, the Veronese mapping $\nu_d$ is a
Zariski closed map $\mathbb{P}^n \to \mathbb{P}^N$. -/
theorem isClosedMap_veroneseMap_projZariski :
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
      projZariskiTopology K (Fin (veroneseAmbientDim n d))
    IsClosedMap (veroneseMap K n d) := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  let _ : TopologicalSpace (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
    projZariskiTopology K (Fin (veroneseAmbientDim n d))
  have hcomp : veroneseMap K n d = Subtype.val ∘ (veroneseHomeomorphZariski K n d) := rfl
  rw [hcomp]
  exact (isClosed_projZariski_veroneseDeterminantalVariety K n d
    ).isClosedEmbedding_subtypeVal.isClosedMap.comp
      (veroneseHomeomorphZariski K n d).isClosedMap

/-- The image $\mathrm{Im}(\nu_d) \subset \mathbb{P}^N$ is Zariski-closed. -/
theorem isClosed_projZariski_range_veroneseMap :
    @IsClosed (ℙ K (Fin (veroneseAmbientDim n d) → K))
      (projZariskiTopology K (Fin (veroneseAmbientDim n d)))
      (Set.range (veroneseMap K n d)) := by
  rw [range_veroneseMap_eq_veroneseDeterminantalVariety]
  exact isClosed_projZariski_veroneseDeterminantalVariety K n d

end ZariskiHomeomorph

end Papers.arxiv_2309_11878
