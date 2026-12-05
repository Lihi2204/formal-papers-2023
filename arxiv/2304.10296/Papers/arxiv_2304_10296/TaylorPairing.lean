module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.MasseyProduct
public import Papers.arxiv_2304_10296.HeisenbergProduct
public import Papers.arxiv_2304_10296.QuadrupleMasseyObstruction
public import Papers.arxiv_2304_10296.TaylorAnnihilator

/-!
# Triple Massey Persistence and Main Theorem

This module completes the formalization of Aleksandar Milivojevic, *On the behavior of Massey
products under field extension* (`arXiv:2304.10296`):

1. **Proposition 3.2 (`poincareDualization_tripleMassey_persistence`)**:
   pushing forward along `i ⊕ Φ : P_n^K(A) → P_n^F(F ⊗_K A)` sends the Taylor annihilator
   witness `t` into `𝒜_{f(z₁), f(z₃)}` and `[ω_A]` to `[ω_{F ⊗_K A}] ≠ 0`, proving persistence
   of non-trivial triple Massey products under arbitrary field extensions `K ⊂ F`.
2. **Theorem 1.1 (`main_theorem`)**:
   combines parts (1)–(4) of the main theorem of `arXiv:2304.10296`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2304_10296

section TriplePersistenceAndMain

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

omit [GradedAlgebra 𝒜] in
lemma isConnectedGradedAlgebra_baseChange (F : Type*) [Field F] [Algebra K F]
    (hconn : IsConnectedGradedAlgebra 𝒜) :
    IsConnectedGradedAlgebra (fun p ↦ (𝒜 p).baseChange F) := by
  refine ⟨fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · rw [eq_bot_iff]
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 k) hy
    clear hy
    induction z with
    | tmul u a =>
      have ham : a.1 ∈ (⊥ : Submodule K A) := hconn.1 k hk ▸ a.2
      have ha0 : a.1 = 0 := by simpa using ham
      simp [Submodule.coe_toBaseChange_tmul, ha0]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [Submodule.coe_add, map_add]
      exact add_mem hz₁ hz₂
  · obtain ⟨z, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 0) hx
    clear hx
    induction z with
    | tmul u a =>
      obtain ⟨c, hc⟩ := hconn.2 a.1 a.2
      refine ⟨u * algebraMap K F c, ?_⟩
      rw [Submodule.coe_toBaseChange_tmul, ← hc, Algebra.TensorProduct.algebraMap_apply,
        mul_comm, ← Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
        TensorProduct.smul_tmul (R := K) (R' := K), Algebra.algebraMap_eq_smul_one]
    | add z₁ z₂ hz₁ hz₂ =>
      obtain ⟨c₁, hc₁⟩ := hz₁
      obtain ⟨c₂, hc₂⟩ := hz₂
      refine ⟨c₁ + c₂, ?_⟩
      simp only [Submodule.coe_add, map_add, hc₁, hc₂]

private lemma exists_field_retraction_k (F : Type*) [Field F] [Algebra K F] :
    ∃ π : F →ₗ[K] K, π 1 = 1 := by
  let f1 : K →ₗ[K] F := LinearMap.toSpanSingleton K F (1 : F)
  have hinj : Function.Injective f1 := by
    intro c₁ c₂ h
    have h' : c₁ • (1 : F) = c₂ • (1 : F) := h
    simpa [Algebra.smul_def] using h'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f1)
  let e : K ≃ₗ[K] LinearMap.range f1 := LinearEquiv.ofInjective f1 hinj
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f1) Q hQ), ?_⟩
  have hmem : (1 : F) ∈ LinearMap.range f1 := ⟨1, by simp [f1]⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f1) Q hQ (1 : F) = ⟨1, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨1, hmem⟩
  have h1 : e 1 = ⟨1, hmem⟩ := Subtype.ext (by simp [e, f1])
  rw [LinearMap.comp_apply, hproj, ← h1]
  exact e.symm_apply_apply 1

private noncomputable def baseChangeProj (F : Type*) [Field F] [Algebra K F] (π : F →ₗ[K] K) :
    F ⊗[K] A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap.comp (LinearMap.rTensor A π)

private lemma baseChangeProj_tmul {F : Type*} [Field F] [Algebra K F] (π : F →ₗ[K] K)
    (c : F) (a : A) :
    baseChangeProj F π (c ⊗ₜ[K] a) = π c • a := by
  simp [baseChangeProj]

private lemma baseChangeProj_one {F : Type*} [Field F] [Algebra K F] {π : F →ₗ[K] K}
    (hπ : π 1 = 1) (a : A) :
    baseChangeProj F π ((1 : F) ⊗ₜ[K] a) = a := by
  rw [baseChangeProj_tmul, hπ, one_smul]

lemma nontrivial_baseChange_of_field (F : Type*) [Field F] [Algebra K F] [Nontrivial A] :
    Nontrivial (F ⊗[K] A) := by
  obtain ⟨π, hπ⟩ := exists_field_retraction_k (K := K) F
  refine ⟨⟨(1 : F) ⊗ₜ[K] (1 : A), 0, fun h0 ↦ ?_⟩⟩
  have h1 : (1 : A) = 0 := by
    calc
      (1 : A) = baseChangeProj F π ((1 : F) ⊗ₜ[K] (1 : A)) := (baseChangeProj_one hπ 1).symm
      _ = baseChangeProj F π 0 := congrArg (baseChangeProj F π) h0
      _ = 0 := map_zero _
  exact one_ne_zero h1

private lemma baseChangeProj_d {F : Type*} [Field F] [Algebra K F] (π : F →ₗ[K] K)
    (x : F ⊗[K] A) :
    baseChangeProj F π (dA.baseChange F x) = dA (baseChangeProj F π x) := by
  induction x with
  | tmul c a =>
    rw [LinearMap.baseChange_tmul, baseChangeProj_tmul, baseChangeProj_tmul, map_smul]
  | add x y hx hy =>
    rw [map_add (dA.baseChange F), map_add (baseChangeProj F π),
      map_add (baseChangeProj F π), hx, hy, map_add dA]

private lemma baseChangeProj_sign {F : Type*} [Field F] [Algebra K F] (π : F →ₗ[K] K)
    (k : ℤ) (x : F ⊗[K] A) :
    baseChangeProj F π (signR F k • x) = signR K k • baseChangeProj F π x := by
  have hsign : signR F k = algebraMap K F (signR K k) := by rw [signR_def, signR_def]; simp
  rw [hsign, IsScalarTower.algebraMap_smul F (signR K k) x, map_smul]

omit [GradedAlgebra 𝒜] in
private lemma baseChangeProj_mem {F : Type*} [Field F] [Algebra K F] (π : F →ₗ[K] K)
    {q : ℤ} {x : F ⊗[K] A} (hx : x ∈ (𝒜 q).baseChange F) :
    baseChangeProj F π x ∈ 𝒜 q := by
  obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' F _ hx
  clear hx
  induction y with
  | tmul c a =>
    simpa [Submodule.coe_toBaseChange_tmul, baseChangeProj_tmul] using
      Submodule.smul_mem _ (π c) a.2
  | add x y hxx hyy =>
    simp only [Submodule.coe_add, map_add]
    exact add_mem hxx hyy

private lemma get_rep_baseChange_k {F : Type*} [Field F] [Algebra K F]
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) {π : F →ₗ[K] K} (hπ : π 1 = 1)
    (p : ℤ) (z : hA.Cohomology) (c : hA.cycles)
    (hc : Ideal.Quotient.mk hA.boundaries.asIdeal c = z)
    (b' : F ⊗[K] A) (hb'_mem : b' ∈ (𝒜 p).baseChange F) (hdb' : dA.baseChange F b' = 0)
    (hcl' : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
      ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩ = hA.baseChangeCohomologyMap F z) :
    ∃ a : A, a ∈ 𝒜 p ∧ ∃ ha : dA a = 0,
      Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩ = z := by
  let a : A := GradedRing.proj 𝒜 p (c : A)
  have ha_mem : a ∈ 𝒜 p := (DirectSum.decompose 𝒜 (c : A) p).2
  have ha_cyc : a ∈ hA.cycles := hA.isHomogeneous_cycles p c.2
  refine ⟨a, ha_mem, hA.mem_cycles.mp ha_cyc, ?_⟩
  rw [← hc, eq_comm, ← sub_eq_zero, ← map_sub (Ideal.Quotient.mk _),
    hA.quotientMk_eq_zero_iff, hA.mem_boundaries]
  have hsub' : (1 : F) ⊗ₜ[K] (c : A) - b' ∈ LinearMap.range (dA.baseChange F) := by
    have h0 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
        ⟨(1 : F) ⊗ₜ[K] (c : A), (hA.baseChange F).mem_cycles.mpr
          (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp c.2,
            TensorProduct.tmul_zero])⟩ =
        Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩ := by
      rw [← TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk, hc, hcl']
    rwa [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, (hA.baseChange F).mem_boundaries] at h0
  obtain ⟨β', hβ'⟩ := hsub'
  refine ⟨baseChangeProj F π β' - GradedRing.proj 𝒜 (p - 1) (baseChangeProj F π β'), ?_⟩
  have hcomm : GradedRing.proj 𝒜 p (dA (baseChangeProj F π β')) =
      dA (GradedRing.proj 𝒜 (p - 1) (baseChangeProj F π β')) := by
    have := hA.isDGLeftModule.map_decompose (p - 1) (baseChangeProj F π β')
    have hp : p - 1 + 1 = p := by omega
    rw [hp] at this
    simpa [GradedRing.proj_apply] using this.symm
  rw [map_sub, ← hcomm, ← baseChangeProj_d, hβ', map_sub, baseChangeProj_one hπ,
    map_sub (GradedRing.proj 𝒜 p)]
  change ((c : A) - baseChangeProj F π b') -
    ((GradedRing.proj 𝒜 p) (c : A) -
      ((DirectSum.decompose 𝒜 (baseChangeProj F π b') p) : A)) = (c : A) - a
  rw [DirectSum.decompose_of_mem_same 𝒜 (baseChangeProj_mem π hb'_mem)]
  dsimp [a]; abel

private lemma get_shift_baseChange_k {F : Type*} [Field F] [Algebra K F]
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (p : ℤ) (a : A) (ha_mem : a ∈ 𝒜 p) (ha : dA a = 0)
    (b' : F ⊗[K] A) (hb'_mem : b' ∈ (𝒜 p).baseChange F) (hdb' : dA.baseChange F b' = 0)
    (heq : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
      ⟨(1 : F) ⊗ₜ[K] a, (hA.baseChange F).mem_cycles.mpr
        (by rw [LinearMap.baseChange_tmul, ha, TensorProduct.tmul_zero])⟩ =
      Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
        ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩) :
    ∃ s' : F ⊗[K] A,
      s' ∈ (𝒜 (p - 1)).baseChange F ∧ (1 : F) ⊗ₜ[K] a - b' = dA.baseChange F s' := by
  have hsub : (1 : F) ⊗ₜ[K] a - b' ∈ LinearMap.range (dA.baseChange F) := by
    rwa [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, (hA.baseChange F).mem_boundaries] at heq
  exact proj_range_of_eq (hA.baseChange F) p
    (sub_mem (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha_mem) hb'_mem) hsub

private lemma baseChange_mul_mem {F : Type*} [Field F] [Algebra K F]
    {p q : ℤ} {x y : F ⊗[K] A}
    (hx : x ∈ (𝒜 p).baseChange F) (hy : y ∈ (𝒜 q).baseChange F) :
    x * y ∈ (𝒜 (p + q)).baseChange F := by
  obtain ⟨x', rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 p) hx
  obtain ⟨y', rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 q) hy
  clear hx hy
  induction x' generalizing y' with
  | tmul u a =>
    induction y' with
    | tmul v b =>
      simpa [Submodule.coe_toBaseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul] using
        Submodule.tmul_mem_baseChange_of_mem (u * v) (SetLike.mul_mem_graded a.2 b.2)
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, Submodule.coe_add, mul_add]
      exact add_mem hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, Submodule.coe_add, add_mul]
    exact add_mem (hx₁ y') (hx₂ y')

private lemma exists_tripleMasseySystem_of_baseChange (F : Type*) [Field F] [Algebra K F]
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hA.Cohomology}
    (hdefF : (hA.baseChange F).IsMasseyDefined (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
      ![hA.baseChangeCohomologyMap F z₁,
        hA.baseChangeCohomologyMap F z₂,
        hA.baseChangeCohomologyMap F z₃]) :
    ∃ a₁ a₂ a₃ u v, hA.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v := by
  rw [TauCeti.IsDGAlgebra.isMasseyDefined_iff] at hdefF
  obtain ⟨aF, hSF⟩ := hdefF
  let a₁' := aF 0 0
  let a₂' := aF 1 1
  let a₃' := aF 2 2
  let u' := aF 0 1
  let v' := aF 1 2
  have ha₁'_mem : a₁' ∈ (𝒜 p₁).baseChange F := by
    have h := hSF.mem_grading (i := 0) (j := 0) le_rfl (by decide)
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree ![p₁, p₂, p₃] 0 0 = p₁ := by simp
    rwa [hdeg] at h
  have ha₂'_mem : a₂' ∈ (𝒜 p₂).baseChange F := by
    have h := hSF.mem_grading (i := 1) (j := 1) le_rfl (by decide)
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree ![p₁, p₂, p₃] 1 1 = p₂ := by simp
    rwa [hdeg] at h
  have ha₃'_mem : a₃' ∈ (𝒜 p₃).baseChange F := by
    have h := hSF.mem_grading (i := 2) (j := 2) le_rfl (by decide)
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree ![p₁, p₂, p₃] 2 2 = p₃ := by simp
    rwa [hdeg] at h
  have hu'_mem : u' ∈ (𝒜 (p₁ + p₂ - 1)).baseChange F := by
    have h := hSF.mem_grading (i := 0) (j := 1) (by decide) (by decide)
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree ![p₁, p₂, p₃] 0 1 = p₁ + p₂ - 1 := by simp
    rwa [hdeg] at h
  have hv'_mem : v' ∈ (𝒜 (p₂ + p₃ - 1)).baseChange F := by
    have h := hSF.mem_grading (i := 1) (j := 2) (by decide) (by decide)
    have hdeg : TauCeti.IsDGAlgebra.masseyDegree ![p₁, p₂, p₃] 1 2 = p₂ + p₃ - 1 := by simp
    rwa [hdeg] at h
  have da₁' : dA.baseChange F a₁' = 0 := (hA.baseChange F).mem_cycles.mp (hSF.diag_mem_cycles 0)
  have da₂' : dA.baseChange F a₂' = 0 := (hA.baseChange F).mem_cycles.mp (hSF.diag_mem_cycles 1)
  have da₃' : dA.baseChange F a₃' = 0 := (hA.baseChange F).mem_cycles.mp (hSF.diag_mem_cycles 2)
  have cla₁' := hSF.diag_class 0
  have cla₂' := hSF.diag_class 1
  have cla₃' := hSF.diag_class 2
  have hdu' : dA.baseChange F u' = ((p₁.negOnePow : ℤ) : F) • (a₁' * a₂') := by
    have hIco : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
    have h0 := hSF.d_val (i := 0) (j := 1) (by decide) (by decide)
    simpa [hIco] using h0
  have hdv' : dA.baseChange F v' = ((p₂.negOnePow : ℤ) : F) • (a₂' * a₃') := by
    have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
    have h1 := hSF.d_val (i := 1) (j := 2) (by decide) (by decide)
    simpa [hIco] using h1
  obtain ⟨π, hπ⟩ := exists_field_retraction_k (K := K) F
  obtain ⟨c₁, hc₁⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨c₂, hc₂⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨c₃, hc₃⟩ := Ideal.Quotient.mk_surjective z₃
  obtain ⟨a₁, ha₁_mem, ha₁, hclass₁⟩ :=
    get_rep_baseChange_k hA hπ p₁ z₁ c₁ hc₁ a₁' ha₁'_mem da₁' cla₁'
  obtain ⟨a₂, ha₂_mem, ha₂, hclass₂⟩ :=
    get_rep_baseChange_k hA hπ p₂ z₂ c₂ hc₂ a₂' ha₂'_mem da₂' cla₂'
  obtain ⟨a₃, ha₃_mem, ha₃, hclass₃⟩ :=
    get_rep_baseChange_k hA hπ p₃ z₃ c₃ hc₃ a₃' ha₃'_mem da₃' cla₃'
  obtain ⟨s₁, hs₁_mem, hs₁⟩ := get_shift_baseChange_k hA p₁ a₁ ha₁_mem ha₁ a₁' ha₁'_mem da₁'
    (by
      have h : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨(1 : F) ⊗ₜ[K] a₁, (hA.baseChange F).mem_cycles.mpr
            (by rw [LinearMap.baseChange_tmul, ha₁, TensorProduct.tmul_zero])⟩ =
        hA.baseChangeCohomologyMap F
          (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a₁, hA.mem_cycles.mpr ha₁⟩) :=
        (TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk F hA ⟨a₁, hA.mem_cycles.mpr ha₁⟩).symm
      rw [h, hclass₁]
      exact cla₁'.symm)
  obtain ⟨s₂, hs₂_mem, hs₂⟩ := get_shift_baseChange_k hA p₂ a₂ ha₂_mem ha₂ a₂' ha₂'_mem da₂'
    (by
      have h : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨(1 : F) ⊗ₜ[K] a₂, (hA.baseChange F).mem_cycles.mpr
            (by rw [LinearMap.baseChange_tmul, ha₂, TensorProduct.tmul_zero])⟩ =
        hA.baseChangeCohomologyMap F
          (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a₂, hA.mem_cycles.mpr ha₂⟩) :=
        (TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk F hA ⟨a₂, hA.mem_cycles.mpr ha₂⟩).symm
      rw [h, hclass₂]
      exact cla₂'.symm)
  obtain ⟨s₃, hs₃_mem, hs₃⟩ := get_shift_baseChange_k hA p₃ a₃ ha₃_mem ha₃ a₃' ha₃'_mem da₃'
    (by
      have h : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
          ⟨(1 : F) ⊗ₜ[K] a₃, (hA.baseChange F).mem_cycles.mpr
            (by rw [LinearMap.baseChange_tmul, ha₃, TensorProduct.tmul_zero])⟩ =
        hA.baseChangeCohomologyMap F
          (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a₃, hA.mem_cycles.mpr ha₃⟩) :=
        (TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk F hA ⟨a₃, hA.mem_cycles.mpr ha₃⟩).symm
      rw [h, hclass₃]
      exact cla₃'.symm)
  let u_B : F ⊗[K] A :=
    u' + signR F p₁ • (s₁ * ((1 : F) ⊗ₜ[K] a₂) + signR F p₁ • (a₁' * s₂))
  let v_B : F ⊗[K] A :=
    v' + signR F p₂ • (s₂ * ((1 : F) ⊗ₜ[K] a₃) + signR F p₂ • (a₂' * s₃))
  have hu_B_mem : u_B ∈ (𝒜 (p₁ + p₂ - 1)).baseChange F := by
    refine add_mem hu'_mem (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_)))
    · have hp : p₁ - 1 + p₂ = p₁ + p₂ - 1 := by omega
      rw [← hp]
      exact baseChange_mul_mem hs₁_mem (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₂_mem)
    · have hp : p₁ + (p₂ - 1) = p₁ + p₂ - 1 := by omega
      rw [← hp]
      exact baseChange_mul_mem ha₁'_mem hs₂_mem
  have hv_B_mem : v_B ∈ (𝒜 (p₂ + p₃ - 1)).baseChange F := by
    refine add_mem hv'_mem (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_)))
    · have hp : p₂ - 1 + p₃ = p₂ + p₃ - 1 := by omega
      rw [← hp]
      exact baseChange_mul_mem hs₂_mem (Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₃_mem)
    · have hp : p₂ + (p₃ - 1) = p₂ + p₃ - 1 := by omega
      rw [← hp]
      exact baseChange_mul_mem ha₂'_mem hs₃_mem
  have hdu_B : dA.baseChange F u_B = signR F p₁ • (((1 : F) ⊗ₜ[K] a₁) * ((1 : F) ⊗ₜ[K] a₂)) := by
    have hterm1 : dA.baseChange F (s₁ * ((1 : F) ⊗ₜ[K] a₂)) =
        ((1 : F) ⊗ₜ[K] a₁ - a₁') * ((1 : F) ⊗ₜ[K] a₂) := by
      rw [(hA.baseChange F).leibniz hs₁_mem, LinearMap.baseChange_tmul, ha₂,
        TensorProduct.tmul_zero, mul_zero, smul_zero, add_zero, ← hs₁]
    have hterm2 : dA.baseChange F (a₁' * s₂) =
        signR F p₁ • (a₁' * ((1 : F) ⊗ₜ[K] a₂ - a₂')) := by
      rw [(hA.baseChange F).leibniz ha₁'_mem, da₁', zero_mul, zero_add, ← hs₂,
        negOnePow_smul_signR (R := F)]
    dsimp [u_B]
    rw [map_add, map_smul, map_add, map_smul, hdu', negOnePow_cast_smul_signR,
      hterm1, hterm2, smul_smul, signR_sq, one_smul, ← smul_add]
    have hmul12 : ((1 : F) ⊗ₜ[K] a₁) * ((1 : F) ⊗ₜ[K] a₂) = (1 : F) ⊗ₜ[K] (a₁ * a₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul (R := K), one_mul]
    congr 1
    rw [sub_mul, mul_sub, sub_add_sub_cancel, add_sub_cancel, hmul12, one_mul]
  have hdv_B : dA.baseChange F v_B = signR F p₂ • (((1 : F) ⊗ₜ[K] a₂) * ((1 : F) ⊗ₜ[K] a₃)) := by
    have hterm1 : dA.baseChange F (s₂ * ((1 : F) ⊗ₜ[K] a₃)) =
        ((1 : F) ⊗ₜ[K] a₂ - a₂') * ((1 : F) ⊗ₜ[K] a₃) := by
      rw [(hA.baseChange F).leibniz hs₂_mem, LinearMap.baseChange_tmul, ha₃,
        TensorProduct.tmul_zero, mul_zero, smul_zero, add_zero, ← hs₂]
    have hterm2 : dA.baseChange F (a₂' * s₃) =
        signR F p₂ • (a₂' * ((1 : F) ⊗ₜ[K] a₃ - a₃')) := by
      rw [(hA.baseChange F).leibniz ha₂'_mem, da₂', zero_mul, zero_add, ← hs₃,
        negOnePow_smul_signR (R := F)]
    dsimp [v_B]
    rw [map_add, map_smul, map_add, map_smul, hdv', negOnePow_cast_smul_signR,
      hterm1, hterm2, smul_smul, signR_sq, one_smul, ← smul_add]
    have hmul23 : ((1 : F) ⊗ₜ[K] a₂) * ((1 : F) ⊗ₜ[K] a₃) = (1 : F) ⊗ₜ[K] (a₂ * a₃) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul (R := K), one_mul]
    congr 1
    rw [sub_mul, mul_sub, sub_add_sub_cancel, add_sub_cancel, hmul23, one_mul]
  refine ⟨a₁, a₂, a₃, baseChangeProj F π u_B, baseChangeProj F π v_B,
    ha₁_mem, ha₂_mem, ha₃_mem, baseChangeProj_mem π hu_B_mem, baseChangeProj_mem π hv_B_mem,
    ⟨ha₁, hclass₁⟩, ⟨ha₂, hclass₂⟩, ⟨ha₃, hclass₃⟩,
    by rw [← baseChangeProj_d, hdu_B, Algebra.TensorProduct.tmul_mul_tmul]
       simp only [one_mul, baseChangeProj_sign, baseChangeProj_one hπ]; rfl,
    by rw [← baseChangeProj_d, hdv_B, Algebra.TensorProduct.tmul_mul_tmul]
       simp only [one_mul, baseChangeProj_sign, baseChangeProj_one hπ]; rfl⟩

private lemma poincareDualizationInl_baseChangeCohomologyMap_mk
    (F : Type*) [Field F] [Algebra K F]
    {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) {a : A} (ha : dA a = 0)
    (hda' : (poincareDualizationDiff (hA.baseChange F) n) ⟨(1 : F) ⊗ₜ[K] a, 0⟩ = 0) :
    Ideal.Quotient.mk (isDGAlgebra_poincareDualization (hA.baseChange F) n).boundaries.asIdeal
        ⟨⟨(1 : F) ⊗ₜ[K] a, 0⟩,
          (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cycles.mpr hda'⟩ =
      (poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F
          (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩)) := by
  have h1 : hA.baseChangeCohomologyMap F
      (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩) =
    Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
      ⟨(1 : F) ⊗ₜ[K] a, (hA.baseChange F).mem_cycles.mpr
        (by rw [LinearMap.baseChange_tmul, ha, TensorProduct.tmul_zero])⟩ :=
    TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk F hA ⟨a, hA.mem_cycles.mpr ha⟩
  rw [h1, TauCeti.DGAlgHom.cohomologyMap_mk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.DGAlgHom.cyclesMap_apply_coe, poincareDualizationInl_apply]

private lemma poincareDualizationInl_baseChange_isTripleMasseySystem
    (F : Type*) [Field F] [Algebra K F]
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hA.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : hA.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v) :
    (isDGAlgebra_poincareDualization (hA.baseChange F) n).IsTripleMasseySystem
      p₁ p₂ p₃
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₁))
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₂))
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₃))
      ⟨(1 : F) ⊗ₜ[K] a₁, 0⟩ ⟨(1 : F) ⊗ₜ[K] a₂, 0⟩ ⟨(1 : F) ⊗ₜ[K] a₃, 0⟩
      ⟨(1 : F) ⊗ₜ[K] u, 0⟩ ⟨(1 : F) ⊗ₜ[K] v, 0⟩ := by
  rcases hT with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩
  have hmap_base {a : A} (ha : dA a = 0) :
      ∃ hda' : (poincareDualizationDiff (hA.baseChange F) n) ⟨(1 : F) ⊗ₜ[K] a, 0⟩ = 0,
        Ideal.Quotient.mk
            (isDGAlgebra_poincareDualization (hA.baseChange F) n).boundaries.asIdeal
          ⟨⟨(1 : F) ⊗ₜ[K] a, 0⟩,
            (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cycles.mpr hda'⟩ =
          (poincareDualizationInl (hA.baseChange F) n).cohomologyMap
            (hA.baseChangeCohomologyMap F
              (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩)) := by
    have hda' : (poincareDualizationDiff (hA.baseChange F) n) ⟨(1 : F) ⊗ₜ[K] a, 0⟩ = 0 := by
      apply PoincareDualization.ext
      · change dA.baseChange F ((1 : F) ⊗ₜ[K] a) = 0
        rw [LinearMap.baseChange_tmul, ha, TensorProduct.tmul_zero]
      · exact map_zero _
    exact ⟨hda', poincareDualizationInl_baseChangeCohomologyMap_mk F hA n ha hda'⟩
  obtain ⟨hda₁', hcla₁'⟩ := hmap_base da₁
  obtain ⟨hda₂', hcla₂'⟩ := hmap_base da₂
  obtain ⟨hda₃', hcla₃'⟩ := hmap_base da₃
  refine ⟨⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₁_mem, fun _ _ ↦ rfl⟩,
    ⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₂_mem, fun _ _ ↦ rfl⟩,
    ⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) ha₃_mem, fun _ _ ↦ rfl⟩,
    ⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) hu_mem, fun _ _ ↦ rfl⟩,
    ⟨Submodule.tmul_mem_baseChange_of_mem (1 : F) hv_mem, fun _ _ ↦ rfl⟩,
    ⟨hda₁', hcla₁'.trans (congrArg ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap ∘
      hA.baseChangeCohomologyMap F) cla₁)⟩,
    ⟨hda₂', hcla₂'.trans (congrArg ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap ∘
      hA.baseChangeCohomologyMap F) cla₂)⟩,
    ⟨hda₃', hcla₃'.trans (congrArg ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap ∘
      hA.baseChangeCohomologyMap F) cla₃)⟩,
    ?_, ?_⟩
  · apply PoincareDualization.ext
    · change dA.baseChange F ((1 : F) ⊗ₜ[K] u) =
        ((p₁.negOnePow : ℤ) : F) • (((1 : F) ⊗ₜ[K] a₁) * ((1 : F) ⊗ₜ[K] a₂))
      have hp1 : ((p₁.negOnePow : ℤ) : F) = algebraMap K F ((p₁.negOnePow : ℤ) : K) := by simp
      rw [LinearMap.baseChange_tmul, hdu, hp1, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        algebraMap_smul, TensorProduct.tmul_smul]
    · change shiftedDualDiff (hA.baseChange F) n 0 =
        ((p₁.negOnePow : ℤ) : F) • (dualActLeft _ 0 + dualActRight 0 _)
      simp [dualActLeft_zero_right, dualActRight_zero_left]
  · apply PoincareDualization.ext
    · change dA.baseChange F ((1 : F) ⊗ₜ[K] v) =
        ((p₂.negOnePow : ℤ) : F) • (((1 : F) ⊗ₜ[K] a₂) * ((1 : F) ⊗ₜ[K] a₃))
      have hp2 : ((p₂.negOnePow : ℤ) : F) = algebraMap K F ((p₂.negOnePow : ℤ) : K) := by simp
      rw [LinearMap.baseChange_tmul, hdv, hp2, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        algebraMap_smul, TensorProduct.tmul_smul]
    · change shiftedDualDiff (hA.baseChange F) n 0 =
        ((p₂.negOnePow : ℤ) : F) • (dualActLeft _ 0 + dualActRight 0 _)
      simp [dualActLeft_zero_right, dualActRight_zero_left]

private lemma poincareDualizationInl_baseChange_tripleMasseyCocycle
    (F : Type*) [Field F] [Algebra K F]
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hA.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : hA.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v)
    (hTF : (isDGAlgebra_poincareDualization (hA.baseChange F) n).IsTripleMasseySystem
      p₁ p₂ p₃
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₁))
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₂))
      ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
        (hA.baseChangeCohomologyMap F z₃))
      ⟨(1 : F) ⊗ₜ[K] a₁, 0⟩ ⟨(1 : F) ⊗ₜ[K] a₂, 0⟩ ⟨(1 : F) ⊗ₜ[K] a₃, 0⟩
      ⟨(1 : F) ⊗ₜ[K] u, 0⟩ ⟨(1 : F) ⊗ₜ[K] v, 0⟩) :
    Ideal.Quotient.mk (isDGAlgebra_poincareDualization (hA.baseChange F) n).boundaries.asIdeal
      ⟨(isDGAlgebra_poincareDualization (hA.baseChange F) n).tripleMasseyCocycle p₁ p₂
          ⟨(1 : F) ⊗ₜ[K] a₁, 0⟩ ⟨(1 : F) ⊗ₜ[K] a₃, 0⟩
          ⟨(1 : F) ⊗ₜ[K] u, 0⟩ ⟨(1 : F) ⊗ₜ[K] v, 0⟩,
        (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cycles.mpr
          (tripleMasseyCocycle_mem_cycles
            (isDGAlgebra_poincareDualization (hA.baseChange F) n) hTF)⟩ =
    poincareDualizationBaseChangeCohomologyMap F hA n
      ((poincareDualizationInl hA n).cohomologyMap
        (Ideal.Quotient.mk hA.boundaries.asIdeal
          ⟨hA.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v,
            hA.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hA hT)⟩)) := by
  rw [TauCeti.DGAlgHom.cohomologyMap_mk, poincareDualizationBaseChangeCohomologyMap_mk]
  congr 1
  apply Subtype.ext
  simp only [TauCeti.DGAlgHom.cyclesMap_apply_coe, poincareDualizationInl_apply]
  apply PoincareDualization.ext
  · change ((p₁.negOnePow : ℤ) : F) • (((1 : F) ⊗ₜ[K] a₁) * ((1 : F) ⊗ₜ[K] v)) +
        (((p₁ + p₂ - 1).negOnePow : ℤ) : F) • (((1 : F) ⊗ₜ[K] u) * ((1 : F) ⊗ₜ[K] a₃)) =
      (1 : F) ⊗ₜ[K]
        (((p₁.negOnePow : ℤ) : K) • (a₁ * v) + (((p₁ + p₂ - 1).negOnePow : ℤ) : K) • (u * a₃))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    simp only [one_mul, Int.cast_smul_eq_zsmul]
  · change ((p₁.negOnePow : ℤ) : F) •
        (dualActLeft ((1 : F) ⊗ₜ[K] a₁) 0 + dualActRight 0 ((1 : F) ⊗ₜ[K] v)) +
      (((p₁ + p₂ - 1).negOnePow : ℤ) : F) •
        (dualActLeft ((1 : F) ⊗ₜ[K] u) 0 + dualActRight 0 ((1 : F) ⊗ₜ[K] a₃)) =
      shiftedDualBaseChange F n 0
    simp [dualActLeft_zero_right, dualActRight_zero_left]

/-- **Proposition 3.2 (`arXiv:2304.10296`, Poincaré dualization & Taylor pairing
proof of triple Massey persistence)**:
for any connected graded-commutative DG `K`-algebra `A` over a field `K` and any field extension
`K ⊂ F`, non-trivial triple Massey products on `A` remain non-trivial on `F ⊗_K A`. -/
theorem poincareDualization_tripleMassey_persistence (F : Type*) [Field F] [Algebra K F]
    [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜]
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hA.Cohomology}
    (htrivF : (hA.baseChange F).IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
      ![hA.baseChangeCohomologyMap F z₁,
        hA.baseChangeCohomologyMap F z₂,
        hA.baseChangeCohomologyMap F z₃]) :
    hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] := by
  by_contra hnot_triv
  obtain ⟨a₁, a₂, a₃, u, v, hT⟩ :=
    exists_tripleMasseySystem_of_baseChange F hA htrivF.isMasseyDefined
  let n : ℤ := p₁ + p₂ + p₃ - 1
  obtain ⟨t, ht_grad, ht_ann, ht_vol⟩ :=
    exists_taylor_pairing_witness hconn hA n hT hnot_triv
  have hcomm_inl (z : hA.Cohomology) :
      poincareDualizationBaseChangeCohomologyMap F hA n
          ((poincareDualizationInl hA n).cohomologyMap z) =
        (poincareDualizationInl (hA.baseChange F) n).cohomologyMap
          (hA.baseChangeCohomologyMap F z) := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [TauCeti.DGAlgHom.cohomologyMap_mk, poincareDualizationBaseChangeCohomologyMap_mk,
      TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mk, TauCeti.DGAlgHom.cohomologyMap_mk]
    congr 1
    apply Subtype.ext
    simp only [TauCeti.DGAlgHom.cyclesMap_apply_coe, poincareDualizationInl_apply]
    exact PoincareDualization.ext rfl (map_zero (shiftedDualBaseChange F n))
  have hf_t_grad :
      poincareDualizationBaseChangeCohomologyMap F hA n t ∈
        (isDGAlgebra_poincareDualization (hA.baseChange F) n).cohomologyGrading
          (n - (p₁ + p₂ + p₃ - 1)) := by
    rw [(isDGAlgebra_poincareDualization hA n).mem_cohomologyGrading] at ht_grad
    obtain ⟨t_el, ht_el_mem, rfl⟩ := ht_grad
    rw [poincareDualizationBaseChangeCohomologyMap_mk]
    exact (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cohomologyGrading.mpr
      ⟨⟨poincareDualizationBaseChangeHom F n t_el.1,
        (isDGAlgebra_poincareDualization (hA.baseChange F) n).mem_cycles.mpr (by
          rw [← poincareDualizationBaseChangeHom_map_d F hA n,
            (isDGAlgebra_poincareDualization hA n).mem_cycles.mp t_el.2, map_zero])⟩,
       poincareDualizationBaseChangeHom_mem_grading F n (n - (p₁ + p₂ + p₃ - 1)) ht_el_mem,
       rfl⟩
  have hf_t_ann :
      poincareDualizationBaseChangeCohomologyMap F hA n t ∈
        taylorAnnihilator (isDGAlgebra_poincareDualization (hA.baseChange F) n)
          ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
            (hA.baseChangeCohomologyMap F z₁))
          ((poincareDualizationInl (hA.baseChange F) n).cohomologyMap
            (hA.baseChangeCohomologyMap F z₃)) := by
    refine ⟨?_, ?_⟩
    · rw [← hcomm_inl z₁, ← (poincareDualizationBaseChangeCohomologyMap F hA n).map_mul,
        ht_ann.1, (poincareDualizationBaseChangeCohomologyMap F hA n).map_zero]
    · rw [← hcomm_inl z₃, ← (poincareDualizationBaseChangeCohomologyMap F hA n).map_mul,
        ht_ann.2, (poincareDualizationBaseChangeCohomologyMap F hA n).map_zero]
  have hTF := poincareDualizationInl_baseChange_isTripleMasseySystem F hA n hT
  have hcoc_eq := poincareDualizationInl_baseChange_tripleMasseyCocycle F hA n hT hTF
  have htrivPF : (isDGAlgebra_poincareDualization (hA.baseChange F) n).IsMasseyTrivial
      (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
      ![(poincareDualizationInl (hA.baseChange F) n).cohomologyMap
          (hA.baseChangeCohomologyMap F z₁),
        (poincareDualizationInl (hA.baseChange F) n).cohomologyMap
          (hA.baseChangeCohomologyMap F z₂),
        (poincareDualizationInl (hA.baseChange F) n).cohomologyMap
          (hA.baseChangeCohomologyMap F z₃)] :=
    (poincareDualization_tripleMasseyTrivial_iff (hA.baseChange F) n p₁ p₂ p₃ _ _ _).mp htrivF
  have hkill := taylor_annihilator_kills_indeterminacy
    (isDGAlgebra_poincareDualization (hA.baseChange F) n) hf_t_grad hf_t_ann hTF htrivPF
  rw [hcoc_eq, ← (poincareDualizationBaseChangeCohomologyMap F hA n).map_mul, ht_vol] at hkill
  let _instNontriv : Nontrivial (F ⊗[K] A) := nontrivial_baseChange_of_field F
  have hconnF := isConnectedGradedAlgebra_baseChange F hconn
  rw [poincareDualizationBaseChangeCohomologyMap_volumeClass F hconn hconnF hA n] at hkill
  exact volumeClass_ne_zero hconnF (hA.baseChange F) n hkill

end TriplePersistenceAndMain

section MainTheorem

/-- **Theorem 1.1 (`arXiv:2304.10296`, Main Theorem)**:
1. There exists a graded-commutative DG `ℝ`-algebra `B` (the truncated Iwasawa model
   `A / A^{\ge 3}`) on which all `n`-fold Massey products (`n ≥ 3`) vanish, yet upon
   complexification `B ⊗_ℝ ℂ` there exist degree-`1` classes whose triple Massey product is
   well-defined and non-trivial.
2. Over any field extension `K ⊂ F`, non-trivial triple Massey products on any DG `K`-algebra `A`
   remain non-trivial on `F ⊗_K A`.
3. There exists a graded-commutative DG `ℝ`-algebra whose quadruple Massey product
   `⟨[x], [y], [y], [x]⟩` is well-defined and non-trivial over `ℝ`, yet becomes trivial upon
   base change to `ℂ`.
4. Over an algebraically closed field `K`, if `A` is a degree-wise finite-dimensional DG
   `K`-algebra, then every non-trivial `n`-fold Massey product on `A` remains non-trivial on
   `F ⊗_K A` for every field extension `K ⊂ F`. -/
theorem main_theorem :
    -- Part (1): Massey products vanish on `B`, yet `B ⊗_ℝ ℂ` has a non-trivial triple Massey
    ((∀ {n : ℕ} (hn : 3 ≤ n) (deg : Fin n → ℤ)
        (z : Fin n → truncatedIwasawaCDGA.1.Cohomology)
        (_hz : ∀ i : Fin n, z i ∈ truncatedIwasawaCDGA.1.cohomologyGrading (deg i))
        (_hdef : truncatedIwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ n) deg z),
        truncatedIwasawaCDGA.1.IsMasseyTrivial (by omega : 2 ≤ n) deg z) ∧
      (∃ z₁ z₂ z₃ : (truncatedIwasawaCDGA.1.baseChange ℂ).Cohomology,
        z₁ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
        z₂ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
        z₃ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
        (truncatedIwasawaCDGA.1.baseChange ℂ).IsMasseyDefined (by omega : 2 ≤ 3) ![1, 1, 1]
          ![z₁, z₂, z₃] ∧
        ¬ (truncatedIwasawaCDGA.1.baseChange ℂ).IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 1, 1]
          ![z₁, z₂, z₃])) ∧
    -- Part (2): persistence of non-trivial triple Massey products under arbitrary field extensions
    (∀ {K F A : Type*} [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A]
        {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}
        (hA : TauCeti.IsDGAlgebra 𝒜 dA) (p₁ p₂ p₃ : ℤ) (z₁ z₂ z₃ : hA.Cohomology),
        (hA.baseChange F).IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
          ![hA.baseChangeCohomologyMap F z₁,
            hA.baseChangeCohomologyMap F z₂,
            hA.baseChangeCohomologyMap F z₃] →
        hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) ∧
    -- Part (3): quadruple Massey product non-trivial over `ℝ`, trivial after base change to `ℂ`
    ((isDGAlgebra_quadruple ℝ (-1)).IsMasseyDefined (by omega : 2 ≤ 4)
        quadDegVec (quadClassVec ℝ (-1)) ∧
      ¬ (isDGAlgebra_quadruple ℝ (-1)).IsMasseyTrivial (by omega : 2 ≤ 4)
        quadDegVec (quadClassVec ℝ (-1)) ∧
      ((isDGAlgebra_quadruple ℝ (-1)).baseChange ℂ).IsMasseyTrivial (by omega : 2 ≤ 4)
        quadDegVec
        (fun i ↦ (isDGAlgebra_quadruple ℝ (-1)).baseChangeCohomologyMap ℂ
          (quadClassVec ℝ (-1) i))) ∧
    -- Part (4): persistence of arbitrary `n`-fold Massey products over algebraically closed fields
    (∀ {K F A : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
        [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
        (_hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
        {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA)
        {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (z : Fin n → hA.Cohomology),
        (hA.baseChange F).IsMasseyTrivial hn deg (fun i ↦ hA.baseChangeCohomologyMap F (z i)) ↔
          hA.IsMasseyTrivial hn deg z) :=
  ⟨⟨fun hn deg z hz hdef ↦ truncatedIwasawa_masseyTrivial hn deg z hz hdef,
    truncatedIwasawaComplex_exists_nonTrivial_tripleMassey⟩,
   fun {_ F} _ _ _ _ _ _ _ _ _ hA p₁ p₂ p₃ z₁ z₂ z₃ ↦
     (TauCeti.IsDGAlgebra.isTripleMasseyTrivial_baseChange_iff (F := F) hA p₁ p₂ p₃ z₁ z₂ z₃).mpr,
   ⟨quadrupleExample_masseyDefined ℝ (-1),
    quadrupleExample_real_not_masseyTrivial,
    quadrupleExample_baseChange_complex_masseyTrivial⟩,
   fun {_ F} _ _ _ _ _ _ _ _ _ hfin _ hA {_} hn deg z ↦
     (TauCeti.IsDGAlgebra.isMasseyTrivial_baseChange_iff_of_isAlgClosed
       (F := F) hA hfin hn deg z).symm⟩

end MainTheorem

end Papers.arxiv_2304_10296
