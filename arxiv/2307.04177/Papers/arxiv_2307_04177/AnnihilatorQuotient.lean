module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.AnnihilatorDual
public import Papers.arxiv_2307_04177.ScalingThenStandard
public import Papers.arxiv_2307_04177.SmoothLineActionQuotient

/-!
# Annihilator Quotient Bundles `(𝒟⁰) / G`, `(𝒟⁰)* / G`, and Direct Theorem 5.4

This module formalizes the restricted cotangent-lift `G`-action and quotient Kirillov reduction
in Sections 5.2–5.3 of `arXiv:2307.04177v3` (`main.tex:1480-1553`) directly on `𝒟⁰ ⊂ T*C` and
`(𝒟⁰)* → C`:

- `SymplecticScalingBundleData.annihilatorCotangentLiftAction`: restricts `(T*Φ^C)_g`
  (`CotangentBundle.instSMul`) to `𝒟⁰` using `projectedKerDistribution_smul_std_eq` and
  `AnnihilatorLine.contMDiffAt_iff_inclusion`.
- `SymplecticScalingBundleData.annihilatorDualCotangentLiftAction`: contragredient action on
  `(𝒟⁰)*`.
- `SymplecticScalingBundleData.AnnihilatorQuotientLine` (`𝒟⁰ / G → K₂`) and
  `SymplecticScalingBundleData.AnnihilatorQuotientDualLine` (`(𝒟⁰)* / G → K₂`).
- `SymplecticScalingBundleData.annihilatorQuotientKirillovBracket` and
  `SymplecticScalingBundleData.mfderiv_comp_scalingThenStd_annihilator` (Theorem 5.4).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold PaperLib.Kirillov Set TauCeti
  TauCeti.CotangentBundle Topology VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### Cotangent-lift `G`-action on `𝒟⁰`, `(𝒟⁰)*`, and direct Theorem 5.4 -/

namespace SymplecticScalingBundleData

section AnnihilatorQuotientReduction

variable {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
  [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂}
  [TopologicalSpace K₂] [ChartedSpace HK₂ K₂]
  [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S]
  [SMulCommClass G S_grp S]
  [MulAction G C] [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C]
  (d : SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C))
  (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
  (hcomm : ∀ (g : G) (x : S), d.qS.proj (g • x) = g • d.qS.proj x)

section CotangentLiftInvariant

variable (hsig_inv : ∀ g : G,
    SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) d.sig = d.sig)
  (hΔ_inv : ∀ (g : G) (x : S),
    mfderiv IM IM (fun y : S ↦ g • y) x (fundamentalVectorField IM d.ξ x) =
      fundamentalVectorField IM d.ξ (g • x))

omit [TopologicalSpace G] [SMulCommClass G S_grp S] [MulAction G C]
  [ContMDiffConstSMul IC ∞ G C] in
include hsig_inv hΔ_inv in
/-- `G`-invariance of `d.liouvilleForm` under `Phi^S_g`. -/
theorem mpullback_std_liouvilleForm_eq (g : G) :
    TauCeti.mpullback IM IM (fun x : S ↦ g • x) d.liouvilleForm.1 = d.liouvilleForm.1 := by
  have h1 : d.liouvilleForm.1 = -RoughForm.interior (fundamentalVectorField IM d.ξ) d.sig.1 := by
    rw [d.liouvilleForm_coe]
    congr 2
    ext x
    exact d.generator_apply x
  rw [h1]
  exact mpullback_std_neg_interior_eq d.sig hsig_inv hΔ_inv g

private lemma heq_of_eqRec_left {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (hxy : h ▸ x = y) : x ≍ y := by
  cases h; exact heq_of_eq hxy

private lemma heq_of_eqRec_right {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {x : P b} {y : P a} (hxy : x = h ▸ y) : x ≍ y := by
  cases h; exact heq_of_eq hxy

private lemma mem_contactDistribution_iff (x : S) (v : TangentSpace IC (d.qS.proj x)) :
    v ∈ d.contactDistribution (d.qS.proj x) ↔ (d.covectorAt x) v = 0 := by
  rw [mem_iff_forall_mem_annihilatorSpace]
  constructor
  · intro hv
    exact hv (d.covectorAt x) (d.covectorAt_mem_annihilatorSpace x)
  · intro hv p hp
    have hc := d.qS.mem_trivOpen_self (d.qS.proj x)
    rw [d.covectorAt_eq_localAnnihilatorFrame hc, smul_apply,
      smul_eq_mul, mul_eq_zero] at hv
    have hloc : d.localAnnihilatorFrame (d.qS.proj x) (d.qS.proj x) v = 0 :=
      hv.resolve_left (d.χ.eval_ne_zero _)
    rw [← d.annihilatorSpace_eq_span_localAnnihilatorFrame hc] at hp
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨r, rfl⟩ := hp
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      smul_apply, smul_eq_mul, hloc, mul_zero]

omit [TopologicalSpace G] [SMulCommClass G S_grp S] in
include hcomm hsig_inv hΔ_inv in
private lemma covectorAt_mfderiv_smul (g : G) (x : S)
    (w : TangentSpace IC (d.qS.proj (g • x))) :
    (d.covectorAt x) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (d.qS.proj (g • x)) w) =
      (d.covectorAt (g • x)) w := by
  obtain ⟨v, hv⟩ := d.surjective_mfderiv_proj (g • x) w
  rw [← hv]
  have h1 := mfderiv_comp (I := IM) (I' := IC) (I'' := IC) (g • x)
    ((contMDiff_const_smul (I := IC) (n := ∞) g⁻¹).contMDiffAt.mdifferentiableAt (by simp))
    (d.qS.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := IM) (I' := IM) (I'' := IC) (g • x)
    (d.qS.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_const_smul (I := IM) (n := ∞) g⁻¹).contMDiffAt.mdifferentiableAt (by simp))
  have heq_mf : mfderiv IM IC (fun y : S ↦ g⁻¹ • d.qS.proj y) (g • x) =
      mfderiv IM IC (fun y : S ↦ d.qS.proj (g⁻¹ • y)) (g • x) :=
    Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall fun y ↦ (hcomm g⁻¹ y).symm)
  have hpt : (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (d.qS.proj (g • x))).comp
      (mfderiv IM IC d.qS.proj (g • x)) =
      (mfderiv IM IC d.qS.proj (g⁻¹ • (g • x))).comp
        (mfderiv IM IM (fun y : S ↦ g⁻¹ • y) (g • x)) := by
    rw [← h1, ← h2]
    exact heq_mf
  have hptv : mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (d.qS.proj (g • x))
      (mfderiv IM IC d.qS.proj (g • x) v) =
      mfderiv IM IC d.qS.proj (g⁻¹ • (g • x))
        (mfderiv IM IM (fun y : S ↦ g⁻¹ • y) (g • x) v) :=
    congrArg (fun L : TangentSpace IM (g • x) →L[ℝ] EC ↦ L v) hpt
  have hcov_gx := congrArg (fun α : TangentSpace IM (g • x) →L[ℝ] ℝ ↦ α v)
    (d.covectorAt_comp_mfderiv_proj (g • x))
  simp only [ContinuousLinearMap.comp_apply] at hcov_gx
  rw [hptv, hcov_gx]
  have haux : ∀ {a : S} (ha : a = x) (u : TangentSpace IM a),
      (d.covectorAt x) (mfderiv IM IC d.qS.proj a u) =
        (d.covectorAt x) (mfderiv IM IC d.qS.proj x (ha ▸ u)) := by
    rintro _ rfl _; rfl
  rw [haux (inv_smul_smul g x)]
  have hcov_proj := congrArg (fun α : TangentSpace IM x →L[ℝ] ℝ ↦
      α (inv_smul_smul g x ▸ mfderiv IM IM (fun y : S ↦ g⁻¹ • y) (g • x) v))
    (d.covectorAt_comp_mfderiv_proj x)
  simp only [ContinuousLinearMap.comp_apply] at hcov_proj
  rw [hcov_proj]
  have hinv := d.mpullback_std_liouvilleForm_eq hsig_inv hΔ_inv g⁻¹
  have hlam : (TauCeti.mpullback IM IM (fun x : S ↦ g⁻¹ • x) d.liouvilleForm.1) (g • x) ![v] =
      d.liouvilleForm.1 (g • x) ![v] := by rw [hinv]
  rw [TauCeti.mpullback_apply] at hlam
  have hvec : (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ g⁻¹ • y) (g • x) (![v] i)) =
      ![mfderiv IM IM (fun y : S ↦ g⁻¹ • y) (g • x) v] := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  have haux_vec : ∀ {a : S} (ha : a = x) (u : TangentSpace IM a),
      d.liouvilleForm.1 a ![u] = d.liouvilleForm.1 x ![ha ▸ u] := by
    rintro _ rfl _; rfl
  rw [hvec, haux_vec (inv_smul_smul g x)] at hlam
  rw [d.liouvilleCovector_apply, d.liouvilleCovector_apply,
    ← d.liouvilleForm_apply, ← d.liouvilleForm_apply]
  exact hlam

omit [TopologicalSpace G] [SMulCommClass G S_grp S] in
include hcomm hsig_inv hΔ_inv in
/-- `G`-invariance of the projected contact distribution `𝒟 = d(q_S)(ker λ)` on `C`. -/
theorem contactDistribution_smul_eq (g : G) (c : C) :
    Submodule.map (mfderiv IC IC (fun y : C ↦ g • y) c).toLinearMap (d.contactDistribution c) =
      d.contactDistribution (g • c) := by
  ext w
  rw [Submodule.mem_map]
  let x := d.qS.localSection c c
  have hx : d.qS.proj x = c := d.qS.proj_localSection (d.qS.mem_trivOpen_self c)
  have hgx : d.qS.proj (g • x) = g • c := by rw [hcomm g x, hx]
  have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : TangentSpace IC c₂),
      v ∈ d.contactDistribution c₂ ↔ (hc ▸ v : TangentSpace IC c₁) ∈ d.contactDistribution c₁ := by
    rintro _ _ rfl _; exact Iff.rfl
  have h1 : mfderiv IC IC (fun y : C ↦ g • y) c
      (inv_smul_smul g c ▸ mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) w) = w := by
    have hc := mfderiv_comp (I := IC) (I' := IC) (I'' := IC) (g • c)
      ((contMDiff_const_smul (I := IC) (n := ∞) g).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_const_smul (I := IC) (n := ∞) g⁻¹).contMDiffAt.mdifferentiableAt (by simp))
    have hcomp : mfderiv IC IC ((fun y : C ↦ g • y) ∘ (fun y : C ↦ g⁻¹ • y)) (g • c) =
        ContinuousLinearMap.id ℝ (TangentSpace IC (g • c)) := by
      rw [show (fun y : C ↦ g • y) ∘ (fun y : C ↦ g⁻¹ • y) = id from
        funext fun y ↦ smul_inv_smul g y, mfderiv_id]
    rw [hcomp] at hc
    have hpt := congrArg (fun L : TangentSpace IC (g • c) →L[ℝ] TangentSpace IC (g • c) ↦
        L w) hc.symm
    rw [ContinuousLinearMap.id_apply] at hpt
    change (mfderiv IC IC (fun y : C ↦ g • y) (g⁻¹ • (g • c)))
        ((mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c)) w) = w at hpt
    have aux : ∀ {a : C} (ha : a = c) (v : TangentSpace IC a),
        mfderiv IC IC (fun y : C ↦ g • y) a v =
          mfderiv IC IC (fun y : C ↦ g • y) c (ha ▸ v) := by
      rintro _ rfl _; rfl
    rw [aux (inv_smul_smul g c)] at hpt
    exact hpt
  have h2 : ∀ u : TangentSpace IC c,
      inv_smul_smul g c ▸
        mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c)
          (mfderiv IC IC (fun y : C ↦ g • y) c u) = u := by
    intro u
    have hc := mfderiv_comp (I := IC) (I' := IC) (I'' := IC) c
      ((contMDiff_const_smul (I := IC) (n := ∞) g⁻¹).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_const_smul (I := IC) (n := ∞) g).contMDiffAt.mdifferentiableAt (by simp))
    have hcomp : mfderiv IC IC ((fun y : C ↦ g⁻¹ • y) ∘ (fun y : C ↦ g • y)) c =
        ContinuousLinearMap.id ℝ (TangentSpace IC c) := by
      rw [show (fun y : C ↦ g⁻¹ • y) ∘ (fun y : C ↦ g • y) = id from
        funext fun y ↦ inv_smul_smul g y, mfderiv_id]
    rw [hcomp] at hc
    have hpt := congrArg (fun L : TangentSpace IC c →L[ℝ] TangentSpace IC c ↦ L u) hc.symm
    rw [ContinuousLinearMap.id_apply] at hpt
    change (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c))
        ((mfderiv IC IC (fun y : C ↦ g • y) c) u) = u at hpt
    have hcast_eq : ∀ {a : C} (ha : a = c) (v : TangentSpace IC a),
        v = u → (ha ▸ v : TangentSpace IC c) = u := by
      rintro _ rfl _ rfl; rfl
    exact hcast_eq (inv_smul_smul g c) _ hpt
  have hcast' : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : TangentSpace IC c₁),
      v ∈ d.contactDistribution c₁ ↔ (hc ▸ v : TangentSpace IC c₂) ∈ d.contactDistribution c₂ := by
    rintro _ _ rfl _; exact Iff.rfl
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine (hcast' hgx.symm (mfderiv IC IC (fun y : C ↦ g • y) c u)).mpr ?_
    rw [d.mem_contactDistribution_iff (g • x)]
    have hu' := (hcast' hx.symm u).mp hu
    rw [d.mem_contactDistribution_iff x] at hu'
    have hcov := d.covectorAt_mfderiv_smul hcomm hsig_inv hΔ_inv g x
      (hgx.symm ▸ mfderiv IC IC (fun y : C ↦ g • y) c u)
    have hrw : (d.covectorAt x) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (d.qS.proj (g • x))
        (hgx.symm ▸ mfderiv IC IC (fun y : C ↦ g • y) c u)) =
        (d.covectorAt x) (hx.symm ▸ (inv_smul_smul g c ▸
          mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c)
            (mfderiv IC IC (fun y : C ↦ g • y) c u))) := by
      have aux : ∀ {a' : C} (hb : a' = g • c) (z : TangentSpace IC (g • c)),
          (d.covectorAt x : EC → ℝ) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) a' (hb.symm ▸ z)) =
            (d.covectorAt x : EC → ℝ)
              (hx.symm ▸ (inv_smul_smul g c ▸
                mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) z :
                TangentSpace IC c) : TangentSpace IC (d.qS.proj x)) := by
        intro a' hb z; subst hb
        have hcast_ec : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : TangentSpace IC c₁),
            (d.covectorAt x : EC → ℝ) (hc ▸ v : TangentSpace IC c₂) =
              (d.covectorAt x : EC → ℝ) v := by
          rintro _ _ rfl _; rfl
        exact ((hcast_ec hx.symm _).trans (hcast_ec (inv_smul_smul g c) _)).symm
      exact aux hgx _
    rw [hrw, h2 u] at hcov
    rw [← hcov]
    exact hu'
  · intro hw
    refine ⟨inv_smul_smul g c ▸ mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) w, ?_, h1⟩
    refine (hcast' hx.symm
      (inv_smul_smul g c ▸ mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) w)).mpr ?_
    rw [d.mem_contactDistribution_iff x]
    have hw' := (hcast' hgx.symm w).mp hw
    rw [d.mem_contactDistribution_iff (g • x)] at hw'
    have hcov := d.covectorAt_mfderiv_smul hcomm hsig_inv hΔ_inv g x (hgx.symm ▸ w)
    have hrw : (d.covectorAt x) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (d.qS.proj (g • x))
        (hgx.symm ▸ w)) =
        (d.covectorAt x) (hx.symm ▸ (inv_smul_smul g c ▸
          mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) w)) := by
      have aux : ∀ {a' : C} (hb : a' = g • c) (z : TangentSpace IC (g • c)),
          (d.covectorAt x : EC → ℝ) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) a' (hb.symm ▸ z)) =
            (d.covectorAt x : EC → ℝ)
              (hx.symm ▸ (inv_smul_smul g c ▸
                mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • c) z :
                TangentSpace IC c) : TangentSpace IC (d.qS.proj x)) := by
        intro a' hb z; subst hb
        have hcast_ec : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : TangentSpace IC c₁),
            (d.covectorAt x : EC → ℝ) (hc ▸ v : TangentSpace IC c₂) =
              (d.covectorAt x : EC → ℝ) v := by
          rintro _ _ rfl _; rfl
        exact ((hcast_ec hx.symm _).trans (hcast_ec (inv_smul_smul g c) _)).symm
      exact aux hgx _
    rw [← hrw, hcov]
    exact hw'

omit [TopologicalSpace G] [SMulCommClass G S_grp S] in
include hcomm hsig_inv hΔ_inv in
/-- The cotangent-lifted `G`-action `(T*Φ^C)_g` preserves the annihilator subbundle `𝒟⁰ ⊂ T*C`. -/
theorem cotangentLift_mem_annihilatorSpace (g : G) (z : TotalSpace ℝ d.AnnihilatorLine) :
    (g • AnnihilatorLine.inclusion z).2 ∈
      annihilatorSpace IC d.contactDistribution (g • z.proj) := by
  refine mem_annihilatorSpace_iff.mpr fun u hu ↦ ?_
  refine (CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion z) u).trans ?_
  have hdist := d.contactDistribution_smul_eq hcomm hsig_inv hΔ_inv g⁻¹ (g • z.proj)
  have hin : g⁻¹ • (g • z.proj) = z.proj := inv_smul_smul g z.proj
  have hu' : mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • z.proj) u ∈
      d.contactDistribution (g⁻¹ • (g • z.proj)) := by
    rw [← hdist]
    exact ⟨u, hu, rfl⟩
  have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : TangentSpace IC c₁),
      v ∈ d.contactDistribution c₁ →
      ((hc ▸ v : TangentSpace IC c₂) ∈ d.contactDistribution c₂) := by
    rintro _ _ rfl _ hv; exact hv
  have hu'' := hcast hin _ hu'
  have hzz : z.2.toAnnihilator.1 ∈ annihilatorSpace IC d.contactDistribution z.proj :=
    z.2.toAnnihilator.2
  have hcast_eval : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (α : TangentSpace IC c₂ →L[ℝ] ℝ)
      (w : TangentSpace IC c₁), α (hc ▸ w) = (α : EC → ℝ) w := by
    rintro _ _ rfl _ _; rfl
  exact (hcast_eval hin z.2.toAnnihilator.1 _).symm.trans (mem_annihilatorSpace_iff.mp hzz _ hu'')

/-- **Restricted cotangent-lift `G`-action `(T*Φ^C)|_{𝒟⁰}` on `𝒟⁰`**
(`main.tex:1503-1505`, Theorem 5.4 part 1). -/
def annihilatorCotangentLiftAction : SmoothLineBundleAction q_C d.AnnihilatorLine where
  act g z := ⟨g • z.proj, ⟨⟨(g • AnnihilatorLine.inclusion z).2,
    d.cotangentLift_mem_annihilatorSpace hcomm hsig_inv hΔ_inv g z⟩⟩⟩
  proj_act _ _ := rfl
  one_act z := by
    refine TotalSpace.ext (one_smul G z.proj) ?_
    refine heq_of_eqRec_left (one_smul G z.proj) ?_
    apply AnnihilatorLine.ext; apply Subtype.ext; ext u
    have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (a : d.AnnihilatorLine c₁)
        (v : TangentSpace IC c₂),
        ((hc ▸ a : d.AnnihilatorLine c₂).toAnnihilator : TangentSpace IC c₂ →L[ℝ] ℝ) v =
          (a.toAnnihilator : TangentSpace IC c₁ →L[ℝ] ℝ) (hc.symm ▸ v) := by
      rintro _ _ rfl _ _; rfl
    change ((one_smul G z.proj ▸ _ : d.AnnihilatorLine z.proj).toAnnihilator :
      TangentSpace IC z.proj →L[ℝ] ℝ) u = _
    rw [hcast]
    have h1 := one_smul G (AnnihilatorLine.inclusion z)
    have aux : ∀ {a b : CotangentBundle IC C} (hab : a = b) (w : EC),
        (a.2 : EC → ℝ) w = (b.2 : EC → ℝ) w := by
      rintro _ _ rfl _; rfl
    have hcast_u : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (w : TangentSpace IC c₂),
        ((hc.symm ▸ w : TangentSpace IC c₁) : EC) = (w : EC) := by
      rintro _ _ rfl _; rfl
    exact (aux h1 _).trans (congrArg (z.2.toAnnihilator.1 : EC → ℝ) (hcast_u (one_smul G z.proj) u))
  mul_act g₁ g₂ z := by
    have hm : (g₁ * g₂) • AnnihilatorLine.inclusion z =
        g₁ • (g₂ • AnnihilatorLine.inclusion z) := mul_smul g₁ g₂ (AnnihilatorLine.inclusion z)
    have hp : (g₁ * g₂) • z.proj = g₁ • (g₂ • z.proj) := mul_smul g₁ g₂ z.proj
    refine TotalSpace.ext hp ?_
    refine heq_of_eqRec_left hp ?_
    apply AnnihilatorLine.ext; apply Subtype.ext; ext u
    have hcast : ∀ {c₁ c₂ : C} (h : c₁ = c₂) (a : d.AnnihilatorLine c₁)
        (v : TangentSpace IC c₂),
        ((h ▸ a : d.AnnihilatorLine c₂).toAnnihilator : TangentSpace IC c₂ →L[ℝ] ℝ) v =
          (a.toAnnihilator : TangentSpace IC c₁ →L[ℝ] ℝ) (h.symm ▸ v) := by
      rintro _ _ rfl _ _; rfl
    change ((hp ▸ _ : d.AnnihilatorLine (g₁ • (g₂ • z.proj))).toAnnihilator :
      TangentSpace IC (g₁ • (g₂ • z.proj)) →L[ℝ] ℝ) u = _
    rw [hcast]
    have aux : ∀ {a b : CotangentBundle IC C} (hab : a = b) (w : EC),
        (a.2 : EC → ℝ) w = (b.2 : EC → ℝ) w := by
      rintro _ _ rfl _; rfl
    have hcast_u : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (w : TangentSpace IC c₂),
        ((hc.symm ▸ w : TangentSpace IC c₁) : EC) = (w : EC) := by
      rintro _ _ rfl _; rfl
    have hinc2 : AnnihilatorLine.inclusion
        ⟨g₂ • z.proj, ⟨⟨(g₂ • AnnihilatorLine.inclusion z).2,
          d.cotangentLift_mem_annihilatorSpace hcomm hsig_inv hΔ_inv g₂ z⟩⟩⟩ =
        g₂ • AnnihilatorLine.inclusion z :=
      CotangentBundle.ext (CotangentBundle.proj_smul g₂ (AnnihilatorLine.inclusion z)).symm
        fun _ ↦ rfl
    change ((g₁ * g₂) • AnnihilatorLine.inclusion z).2
        ((hp.symm ▸ u : TangentSpace IC ((g₁ * g₂) • z.proj)) : EC) =
      (g₁ • AnnihilatorLine.inclusion ⟨g₂ • z.proj, ⟨⟨(g₂ • AnnihilatorLine.inclusion z).2,
        d.cotangentLift_mem_annihilatorSpace hcomm hsig_inv hΔ_inv g₂ z⟩⟩⟩).2 (u : EC)
    rw [hinc2]
    exact (aux hm _).trans
      (congrArg (fun w : EC ↦ (g₁ • (g₂ • AnnihilatorLine.inclusion z)).2 w) (hcast_u hp u))
  act_add g c v₁ v₂ := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    apply AnnihilatorLine.ext; apply Subtype.ext; ext u
    have h0 := CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion ⟨c, v₁ + v₂⟩) u
    have h1 := CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion ⟨c, v₁⟩) u
    have h2 := CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion ⟨c, v₂⟩) u
    change (g • AnnihilatorLine.inclusion ⟨c, v₁ + v₂⟩).2 u =
      (g • AnnihilatorLine.inclusion ⟨c, v₁⟩).2 u +
      (g • AnnihilatorLine.inclusion ⟨c, v₂⟩).2 u
    rw [h0, h1, h2]
    rfl
  act_smul g c r v := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    apply AnnihilatorLine.ext; apply Subtype.ext; ext u
    have h0 := CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion ⟨c, r • v⟩) u
    have h1 := CotangentBundle.smul_snd_apply g (AnnihilatorLine.inclusion ⟨c, v⟩) u
    change (g • AnnihilatorLine.inclusion ⟨c, r • v⟩).2 u =
      r * (g • AnnihilatorLine.inclusion ⟨c, v⟩).2 u
    rw [h0, h1]
    rfl
  contMDiff_act p₀ := by
    rw [AnnihilatorLine.contMDiffAt_iff_inclusion]
    have hin : (fun p : G × TotalSpace ℝ d.AnnihilatorLine ↦
        AnnihilatorLine.inclusion ⟨p.1 • p.2.proj, ⟨⟨(p.1 • AnnihilatorLine.inclusion p.2).2,
          d.cotangentLift_mem_annihilatorSpace hcomm hsig_inv hΔ_inv p.1 p.2⟩⟩⟩) =
        fun p : G × TotalSpace ℝ d.AnnihilatorLine ↦
          p.1 • AnnihilatorLine.inclusion p.2 := by
      funext p
      exact CotangentBundle.ext
        (CotangentBundle.proj_smul p.1 (AnnihilatorLine.inclusion p.2)).symm fun _ ↦ rfl
    rw [hin]
    exact ((contMDiff_smul (I := IG) (I' := IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) (n := ∞)).contMDiffAt).comp
      p₀ (contMDiffAt_fst.prodMk
        (AnnihilatorLine.contMDiff_inclusion.contMDiffAt.comp p₀ contMDiffAt_snd))

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] in
@[simp] theorem inclusion_annihilatorCotangentLiftAction (g : G)
    (z : TotalSpace ℝ d.AnnihilatorLine) :
    AnnihilatorLine.inclusion
        ((d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv).act g z) =
      g • AnnihilatorLine.inclusion z :=
  CotangentBundle.ext (CotangentBundle.proj_smul g (AnnihilatorLine.inclusion z)).symm fun _ ↦ rfl

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] in
include hcomm hsig_inv hΔ_inv in
/-- Equivariance of `d.annihilatorAt : S → 𝒟⁰` under the cotangent-lift `G`-action:
`g • d.annihilatorAt x = d.annihilatorAt (g • x)`. -/
theorem annihilatorCotangentLift_annihilatorAt (g : G) (x : S) :
    (d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv).act g
        ⟨d.qS.proj x, d.annihilatorAt x⟩ =
      ⟨d.qS.proj (g • x), d.annihilatorAt (g • x)⟩ := by
  have hp : d.qS.proj (g • x) = g • d.qS.proj x := hcomm g x
  refine TotalSpace.ext hp.symm ?_
  refine heq_of_eqRec_left hp.symm ?_
  apply AnnihilatorLine.ext; apply Subtype.ext
  have hcast_eq : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (a : d.AnnihilatorLine c₁),
      ((hc ▸ a : d.AnnihilatorLine c₂).toAnnihilator : TangentSpace IC c₂ →L[ℝ] ℝ) =
        hc ▸ (a.toAnnihilator : TangentSpace IC c₁ →L[ℝ] ℝ) := by
    rintro _ _ rfl _; rfl
  have hcov : (hp.symm ▸
      ((d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv).act g
        ⟨d.qS.proj x, d.annihilatorAt x⟩).2.toAnnihilator.1 :
      TangentSpace IC (d.qS.proj (g • x)) →L[ℝ] ℝ) = d.covectorAt (g • x) := by
    dsimp only [annihilatorCotangentLiftAction]
    apply d.eq_covectorAt_of_comp_mfderiv_proj
    ext v
    have hpre : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (α : TangentSpace IC c₁ →L[ℝ] ℝ)
        (w : TangentSpace IC c₂), (hc ▸ α) w = (α : EC → ℝ) (w : EC) := by
      rintro _ _ rfl _ _; rfl
    rw [ContinuousLinearMap.comp_apply]
    refine (hpre hp.symm _ _).trans ?_
    have hsm : (g • AnnihilatorLine.inclusion ⟨d.qS.proj x, d.annihilatorAt x⟩).2
        (mfderiv IM IC d.qS.proj (g • x) v) =
        (d.covectorAt x) (mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • d.qS.proj x)
          (mfderiv IM IC d.qS.proj (g • x) v)) :=
      CotangentBundle.smul_snd_apply g
        (AnnihilatorLine.inclusion ⟨d.qS.proj x, d.annihilatorAt x⟩)
        (mfderiv IM IC d.qS.proj (g • x) v)
    change (g • AnnihilatorLine.inclusion ⟨d.qS.proj x, d.annihilatorAt x⟩).2
      (mfderiv IM IC d.qS.proj (g • x) v) = _
    rw [hsm]
    have haux : ∀ {a : C} (ha : a = g • d.qS.proj x) (w : TangentSpace IC a),
        mfderiv IC IC (fun y : C ↦ g⁻¹ • y) (g • d.qS.proj x) (w : EC) =
          mfderiv IC IC (fun y : C ↦ g⁻¹ • y) a w := by
      rintro _ rfl _; rfl
    rw [haux hp (mfderiv IM IC d.qS.proj (g • x) v),
      d.covectorAt_mfderiv_smul hcomm hsig_inv hΔ_inv g x]
    exact congrArg (fun α : TangentSpace IM (g • x) →L[ℝ] ℝ ↦ α v)
      (d.covectorAt_comp_mfderiv_proj (g • x))
  dsimp only [annihilatorCotangentLiftAction] at hcov ⊢
  rw [hcast_eq hp.symm]
  exact hcov

private def annihilatorDualActAux
    (actL : SmoothLineBundleAction q_C d.AnnihilatorLine)
    (g : G) (z : TotalSpace ℝ d.AnnihilatorDual) : TotalSpace ℝ d.AnnihilatorDual :=
  ⟨g • z.proj,
    ⟨{ toFun := fun w ↦ z.2.toLinearMap
          (inv_smul_smul g z.proj ▸ actL.actFiber g⁻¹ (g • z.proj) w)
       map_add' := fun w₁ w₂ ↦ by
         have hc : ∀ {c₁ c₂ : C} (h : c₁ = c₂) (a b : d.AnnihilatorLine c₁),
             h ▸ (a + b) = (h ▸ a) + (h ▸ b) := by rintro _ _ rfl _ _; rfl
         rw [map_add, hc, map_add]
       map_smul' := fun r w ↦ by
         have hc : ∀ {c₁ c₂ : C} (h : c₁ = c₂) (c : ℝ) (a : d.AnnihilatorLine c₁),
             h ▸ (c • a) = c • (h ▸ a) := by rintro _ _ rfl _ _; rfl
         rw [map_smul, hc, map_smul, RingHom.id_apply, smul_eq_mul] }⟩⟩

omit [LieGroup IG ∞ G] [FiniteDimensional ℝ EK₂] [MulAction G S]
  [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
  [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C] in
private lemma annihilatorDualActAux_one
    (actL : SmoothLineBundleAction q_C d.AnnihilatorLine)
    (z : TotalSpace ℝ d.AnnihilatorDual) :
    d.annihilatorDualActAux q_C actL 1 z = z := by
  refine TotalSpace.ext (one_smul G z.proj) ?_
  refine heq_of_eqRec_left (P := d.AnnihilatorDual) (one_smul G z.proj) ?_
  apply AnnihilatorDual.ext; apply LinearMap.ext; intro w
  have hcast : ∀ {c₁ c₂ : C} (h : c₁ = c₂) (b : d.AnnihilatorDual c₁)
      (v : d.AnnihilatorLine c₂), (h ▸ b).toLinearMap v = b.toLinearMap (h.symm ▸ v) := by
    rintro _ _ rfl _ _; rfl
  dsimp only [annihilatorDualActAux]
  rw [hcast]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have hmk : (⟨z.proj, inv_smul_smul (1 : G) z.proj ▸
      actL.actFiber (1 : G)⁻¹ ((1 : G) • z.proj) ((one_smul G z.proj).symm ▸ w)⟩ :
      TotalSpace ℝ d.AnnihilatorLine) = ⟨z.proj, w⟩ := by
    calc (⟨z.proj, inv_smul_smul (1 : G) z.proj ▸
        actL.actFiber (1 : G)⁻¹ ((1 : G) • z.proj) ((one_smul G z.proj).symm ▸ w)⟩ :
        TotalSpace ℝ d.AnnihilatorLine)
        = actL.act (1 : G)⁻¹ ⟨(1 : G) • z.proj, (one_smul G z.proj).symm ▸ w⟩ := by
          rw [← actL.mk_actFiber]
          refine TotalSpace.ext (inv_smul_smul (1 : G) z.proj).symm
            (eqRec_heq (inv_smul_smul (1 : G) z.proj) _)
      _ = actL.act (1 : G)⁻¹ ⟨z.proj, w⟩ := by
          congr 1
          refine TotalSpace.ext (one_smul G z.proj) (eqRec_heq (one_smul G z.proj).symm w)
      _ = ⟨z.proj, w⟩ := by rw [inv_one, actL.one_act]
  exact eq_of_heq (TotalSpace.mk.inj hmk).2

omit [LieGroup IG ∞ G] [FiniteDimensional ℝ EK₂] [MulAction G S]
  [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
  [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C] in
private lemma annihilatorDualActAux_mul
    (actL : SmoothLineBundleAction q_C d.AnnihilatorLine)
    (g₁ g₂ : G) (z : TotalSpace ℝ d.AnnihilatorDual) :
    d.annihilatorDualActAux q_C actL (g₁ * g₂) z =
      d.annihilatorDualActAux q_C actL g₁ (d.annihilatorDualActAux q_C actL g₂ z) := by
  have hp : (g₁ * g₂) • z.proj = g₁ • (g₂ • z.proj) := mul_smul g₁ g₂ z.proj
  refine TotalSpace.ext hp ?_
  refine heq_of_eqRec_left (P := d.AnnihilatorDual) hp ?_
  apply AnnihilatorDual.ext; apply LinearMap.ext; intro w
  have hcast : ∀ {c₁ c₂ : C} (h : c₁ = c₂) (b : d.AnnihilatorDual c₁)
      (v : d.AnnihilatorLine c₂), (h ▸ b).toLinearMap v = b.toLinearMap (h.symm ▸ v) := by
    rintro _ _ rfl _ _; rfl
  dsimp only [annihilatorDualActAux]
  rw [hcast]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have h1 : (⟨z.proj, inv_smul_smul (g₁ * g₂) z.proj ▸
      actL.actFiber (g₁ * g₂)⁻¹ ((g₁ * g₂) • z.proj) (hp.symm ▸ w)⟩ :
      TotalSpace ℝ d.AnnihilatorLine) =
      actL.act (g₁ * g₂)⁻¹ ⟨g₁ • (g₂ • z.proj), w⟩ := by
    calc (⟨z.proj, inv_smul_smul (g₁ * g₂) z.proj ▸
        actL.actFiber (g₁ * g₂)⁻¹ ((g₁ * g₂) • z.proj) (hp.symm ▸ w)⟩ :
        TotalSpace ℝ d.AnnihilatorLine)
        = actL.act (g₁ * g₂)⁻¹ ⟨(g₁ * g₂) • z.proj, hp.symm ▸ w⟩ := by
          rw [← actL.mk_actFiber]
          refine TotalSpace.ext (inv_smul_smul (g₁ * g₂) z.proj).symm
            (eqRec_heq (inv_smul_smul (g₁ * g₂) z.proj) _)
      _ = actL.act (g₁ * g₂)⁻¹ ⟨g₁ • (g₂ • z.proj), w⟩ := by
          congr 1
          refine TotalSpace.ext hp (eqRec_heq hp.symm w)
  have h2 : (⟨z.proj, inv_smul_smul g₂ z.proj ▸
      actL.actFiber g₂⁻¹ (g₂ • z.proj) (inv_smul_smul g₁ (g₂ • z.proj) ▸
        actL.actFiber g₁⁻¹ (g₁ • (g₂ • z.proj)) w)⟩ : TotalSpace ℝ d.AnnihilatorLine) =
      actL.act (g₁ * g₂)⁻¹ ⟨g₁ • (g₂ • z.proj), w⟩ := by
    calc (⟨z.proj, inv_smul_smul g₂ z.proj ▸
        actL.actFiber g₂⁻¹ (g₂ • z.proj) (inv_smul_smul g₁ (g₂ • z.proj) ▸
          actL.actFiber g₁⁻¹ (g₁ • (g₂ • z.proj)) w)⟩ : TotalSpace ℝ d.AnnihilatorLine)
        = actL.act g₂⁻¹ ⟨g₂ • z.proj, inv_smul_smul g₁ (g₂ • z.proj) ▸
            actL.actFiber g₁⁻¹ (g₁ • (g₂ • z.proj)) w⟩ := by
          rw [← actL.mk_actFiber]
          refine TotalSpace.ext (inv_smul_smul g₂ z.proj).symm
            (eqRec_heq (inv_smul_smul g₂ z.proj) _)
      _ = actL.act g₂⁻¹ (actL.act g₁⁻¹ ⟨g₁ • (g₂ • z.proj), w⟩) := by
          congr 1
          rw [← actL.mk_actFiber]
          refine TotalSpace.ext (inv_smul_smul g₁ (g₂ • z.proj)).symm
            (eqRec_heq (inv_smul_smul g₁ (g₂ • z.proj)) _)
      _ = actL.act (g₁ * g₂)⁻¹ ⟨g₁ • (g₂ • z.proj), w⟩ := by
          rw [← actL.mul_act, ← mul_inv_rev]
  exact eq_of_heq (TotalSpace.mk.inj (h1.trans h2.symm)).2

/-- Contragredient `G`-action on the dual annihilator line bundle `(𝒟⁰)* → C`. -/
def annihilatorDualCotangentLiftAction : SmoothLineBundleAction q_C d.AnnihilatorDual where
  act g z := d.annihilatorDualActAux q_C
    (d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv) g z
  proj_act _ _ := rfl
  one_act z := d.annihilatorDualActAux_one q_C _ z
  mul_act g₁ g₂ z := d.annihilatorDualActAux_mul q_C _ g₁ g₂ z
  act_add g c b₁ b₂ := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    apply AnnihilatorDual.ext; apply LinearMap.ext; intro w
    dsimp only [annihilatorDualActAux, LinearMap.coe_mk, AddHom.coe_mk]
    change (b₁ + b₂).toLinearMap _ = b₁.toLinearMap _ + b₂.toLinearMap _
    rw [AnnihilatorDual.toLinearMap_add, LinearMap.add_apply]
  act_smul g c r b := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    apply AnnihilatorDual.ext; apply LinearMap.ext; intro w
    dsimp only [annihilatorDualActAux, LinearMap.coe_mk, AddHom.coe_mk]
    change (r • b).toLinearMap _ = r • b.toLinearMap _
    rw [AnnihilatorDual.toLinearMap_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  contMDiff_act p₀ := by
    let actL := d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
    rw [contMDiffAt_totalSpace_iff]
    have hbase : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) IC ∞
        (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.1 • p.2.proj) p₀ :=
      (contMDiff_smul (I := IG) (I' := IC) (n := ∞)).contMDiffAt.comp p₀
        (contMDiffAt_fst.prodMk ((contMDiff_proj d.AnnihilatorDual).contMDiffAt.comp p₀
          contMDiffAt_snd))
    refine ⟨hbase, ?_⟩
    let idx : C → C := (d.qS.associatedDualLineCore d.χ).indexAt
    let c₀ := p₀.2.proj
    let c₀' := p₀.1 • c₀
    let eD₀ := trivializationAt ℝ d.AnnihilatorDual c₀
    let eL₀ := trivializationAt ℝ d.AnnihilatorLine c₀
    have hc₀ : c₀ ∈ d.qS.trivOpen (idx c₀) := by
      rw [← d.qS.baseSet_localTriv_associatedDualLineCore]
      exact mem_baseSet_trivializationAt ℝ (d.qS.AssociatedDualLine d.χ) c₀
    have hc₀' : c₀' ∈ d.qS.trivOpen (idx c₀') := by
      rw [← d.qS.baseSet_localTriv_associatedDualLineCore]
      exact mem_baseSet_trivializationAt ℝ (d.qS.AssociatedDualLine d.χ) c₀'
    let s₀ : C → TotalSpace ℝ d.AnnihilatorLine := fun c ↦
      ⟨c, d.associatedLineFiberEquiv c
        (((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).symmₗ ℝ c 1)⟩
    let s₀' : C → TotalSpace ℝ d.AnnihilatorLine := fun c' ↦
      ⟨c', d.associatedLineFiberEquiv c'
        (((d.qS.associatedLineCore d.χ).localTriv (idx c₀')).symmₗ ℝ c' 1)⟩
    have hs₀_smooth : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ)) ∞ s₀ c₀ := by
      refine d.contMDiffAt_totalSpace_associatedLineEquiv
        (g := fun c ↦ (⟨c, ((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).symmₗ ℝ c 1⟩ :
          TotalSpace ℝ (d.qS.AssociatedLine d.χ))) ?_
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ?_⟩
      let e₁ := trivializationAt ℝ (d.qS.AssociatedLine d.χ) (idx c₀)
      let e₂ := trivializationAt ℝ (d.qS.AssociatedLine d.χ) c₀
      have he₁_base : e₁.baseSet = d.qS.trivOpen (idx c₀) := by
        dsimp only [e₁]
        rw [d.qS.trivializationAt_associatedLine, d.qS.baseSet_localTriv_associatedLineCore]
      have hnbhd' : e₁.baseSet ∩ e₂.baseSet ∈ 𝓝 c₀ := by
        rw [he₁_base]
        exact ((d.qS.isOpen_trivOpen (idx c₀)).inter e₂.open_baseSet).mem_nhds
          ⟨hc₀, mem_baseSet_trivializationAt ℝ (d.qS.AssociatedLine d.χ) c₀⟩
      have hcc : ContMDiffAt IC 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
          (fun c ↦ (e₁.coordChangeL ℝ e₂ c : ℝ →L[ℝ] ℝ)) c₀ :=
        (contMDiffOn_coordChangeL (IB := IC) e₁ e₂).contMDiffAt hnbhd'
      refine (hcc.clm_apply (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq ?_
      filter_upwards [hnbhd'] with c hc
      have h1 := e₁.coordChangeL_apply (R := ℝ) e₂ hc (1 : ℝ)
      have hsym : ((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).symmₗ ℝ c 1 =
          e₁.symm c 1 := by
        dsimp only [e₁]
        rw [d.qS.trivializationAt_associatedLine, Trivialization.symmₗ_apply _ (by
          rw [d.qS.baseSet_localTriv_associatedLineCore]; rw [he₁_base] at hc; exact hc.1)]
      rw [hsym]
      exact h1.symm
    have hs₀'_smooth : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ)) ∞ s₀' c₀' := by
      refine d.contMDiffAt_totalSpace_associatedLineEquiv
        (g := fun c' ↦ (⟨c', ((d.qS.associatedLineCore d.χ).localTriv (idx c₀')).symmₗ ℝ c' 1⟩ :
          TotalSpace ℝ (d.qS.AssociatedLine d.χ))) ?_
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ?_⟩
      let e₁ := trivializationAt ℝ (d.qS.AssociatedLine d.χ) (idx c₀')
      let e₂ := trivializationAt ℝ (d.qS.AssociatedLine d.χ) c₀'
      have he₁_base : e₁.baseSet = d.qS.trivOpen (idx c₀') := by
        dsimp only [e₁]
        rw [d.qS.trivializationAt_associatedLine, d.qS.baseSet_localTriv_associatedLineCore]
      have hnbhd' : e₁.baseSet ∩ e₂.baseSet ∈ 𝓝 c₀' := by
        rw [he₁_base]
        exact ((d.qS.isOpen_trivOpen (idx c₀')).inter e₂.open_baseSet).mem_nhds
          ⟨hc₀', mem_baseSet_trivializationAt ℝ (d.qS.AssociatedLine d.χ) c₀'⟩
      have hcc : ContMDiffAt IC 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
          (fun c' ↦ (e₁.coordChangeL ℝ e₂ c' : ℝ →L[ℝ] ℝ)) c₀' :=
        (contMDiffOn_coordChangeL (IB := IC) e₁ e₂).contMDiffAt hnbhd'
      refine (hcc.clm_apply (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq ?_
      filter_upwards [hnbhd'] with c' hc'
      have h1 := e₁.coordChangeL_apply (R := ℝ) e₂ hc' (1 : ℝ)
      have hsym : ((d.qS.associatedLineCore d.χ).localTriv (idx c₀')).symmₗ ℝ c' 1 =
          e₁.symm c' 1 := by
        dsimp only [e₁]
        rw [d.qS.trivializationAt_associatedLine, Trivialization.symmₗ_apply _ (by
          rw [d.qS.baseSet_localTriv_associatedLineCore]; rw [he₁_base] at hc'; exact hc'.1)]
      rw [hsym]
      exact h1.symm
    have hpull_smooth : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) (IC.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦
          actL.act p.1⁻¹ (s₀' (p.1 • p.2.proj))) p₀ := by
      have hinv : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) IG ∞
          (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.1⁻¹) p₀ :=
        ((contMDiff_inv IG ∞).comp contMDiff_fst).contMDiffAt
      have hs'_comp : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) (IC.prod 𝓘(ℝ, ℝ)) ∞
          (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ s₀' (p.1 • p.2.proj)) p₀ :=
        hs₀'_smooth.comp p₀ hbase
      exact (actL.contMDiff_act.contMDiffAt).comp p₀ (hinv.prodMk hs'_comp)
    have ha_smooth : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦
          (eL₀ (actL.act p.1⁻¹ (s₀' (p.1 • p.2.proj)))).2) p₀ := by
      have hproj_eq : (actL.act p₀.1⁻¹ (s₀' (p₀.1 • p₀.2.proj))).proj = c₀ := by
        rw [actL.proj_act]; simp [s₀', c₀]
      rw [Bundle.contMDiffAt_totalSpace_iff] at hpull_smooth
      simpa only [hproj_eq] using hpull_smooth.2
    have hq₀_smooth : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ (eL₀ (s₀ p.2.proj)).2) p₀ := by
      have hproj_s : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) IC ∞
          (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.2.proj) p₀ :=
        (contMDiff_proj d.AnnihilatorDual).contMDiffAt.comp p₀ contMDiffAt_snd
      have hs0_comp := hs₀_smooth.comp p₀ hproj_s
      rw [Bundle.contMDiffAt_totalSpace_iff] at hs0_comp
      exact hs0_comp.2
    have hq₀_ne : (eL₀ (s₀ p₀.2.proj)).2 ≠ 0 := by
      have heL₀ : p₀.2.proj ∈ eL₀.baseSet := mem_baseSet_trivializationAt ℝ d.AnnihilatorLine c₀
      have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL₀ heL₀) (s₀ c₀).2
      intro h0
      have hlin0 : eL₀.linearMapAt ℝ c₀ (s₀ c₀).2 = 0 := by rw [hlin]; exact h0
      have hsym := congrArg (eL₀.symmₗ ℝ c₀) hlin0
      rw [Trivialization.symmₗ_linearMapAt eL₀ heL₀, map_zero] at hsym
      have hinj := (d.associatedLineFiberEquiv c₀).injective (hsym.trans (map_zero _).symm)
      have hbase_mem : c₀ ∈ ((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).baseSet := by
        rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hc₀
      have hlinL := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
        ((d.qS.associatedLineCore d.χ).localTriv (idx c₀)) hbase_mem)
        (((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).symmₗ ℝ c₀ 1)
      have hlinL' : (((d.qS.associatedLineCore d.χ).localTriv (idx c₀))
          ⟨c₀, ((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).symmₗ ℝ c₀ 1⟩).2 = 1 := by
        rw [← hlinL]
        exact Trivialization.linearMapAt_symmₗ _ hbase_mem 1
      rw [hinj, (((d.qS.associatedLineCore d.χ).localTriv (idx c₀)).linear ℝ hbase_mem).map_zero]
        at hlinL'
      exact one_ne_zero hlinL'.symm
    have hcoord_smooth : ContMDiffAt (IG.prod (IC.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ (eD₀ p.2).2) p₀ := by
      have hid := contMDiffAt_id (I := IC.prod 𝓘(ℝ, ℝ)) (n := ∞) (x := p₀.2)
      rw [Bundle.contMDiffAt_totalSpace_iff] at hid
      exact hid.2.comp p₀ contMDiffAt_snd
    refine (hcoord_smooth.mul (ha_smooth.div₀ hq₀_smooth hq₀_ne)).congr_of_eventuallyEq ?_
    have hU₁ : (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.1 • p.2.proj) ⁻¹'
        d.qS.trivOpen (idx c₀') ∈ 𝓝 p₀ :=
      hbase.continuousAt.preimage_mem_nhds ((d.qS.isOpen_trivOpen (idx c₀')).mem_nhds hc₀')
    have hU₂ : (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.2.proj) ⁻¹'
        d.qS.trivOpen (idx c₀) ∈ 𝓝 p₀ :=
      ((d.qS.isOpen_trivOpen (idx c₀)).preimage
        ((FiberBundle.continuous_proj ℝ d.AnnihilatorDual).comp continuous_snd)).mem_nhds hc₀
    have hU₃ : (fun p : G × TotalSpace ℝ d.AnnihilatorDual ↦ p.2.proj) ⁻¹'
        eL₀.baseSet ∈ 𝓝 p₀ :=
      (eL₀.open_baseSet.preimage
        ((FiberBundle.continuous_proj ℝ d.AnnihilatorDual).comp continuous_snd)).mem_nhds
        (mem_baseSet_trivializationAt ℝ d.AnnihilatorLine c₀)
    have hq₀_nhds : ∀ᶠ p : G × TotalSpace ℝ d.AnnihilatorDual in 𝓝 p₀,
        (eL₀ (s₀ p.2.proj)).2 ≠ 0 := hq₀_smooth.continuousAt.eventually_ne hq₀_ne
    filter_upwards [hU₁, hU₂, hU₃, hq₀_nhds] with p hp₁ hp₂ hp₃ hq₀p
    have heval_triv : ∀ (b₀ b : C) (hb : b ∈ d.qS.trivOpen (idx b₀)) (β : d.AnnihilatorDual b),
        (trivializationAt ℝ d.AnnihilatorDual b₀ ⟨b, β⟩).2 =
          β.toLinearMap (d.associatedLineFiberEquiv b
            (((d.qS.associatedLineCore d.χ).localTriv (idx b₀)).symmₗ ℝ b 1)) := by
      intro b₀ b hb β
      rw [AnnihilatorDual.trivializationAt_apply]
      have hpair := d.qS.associatedDualPairing_eq_localTriv d.χ (idx b₀)
        ((d.dualFiberEquiv b).symm β)
        (((d.qS.associatedLineCore d.χ).localTriv (idx b₀)).symmₗ ℝ b 1)
      have hhb : b ∈ ((d.qS.associatedLineCore d.χ).localTriv (idx b₀)).baseSet := by
        rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hb
      have hl1 : (((d.qS.associatedLineCore d.χ).localTriv (idx b₀))
          ⟨b, ((d.qS.associatedLineCore d.χ).localTriv (idx b₀)).symmₗ ℝ b 1⟩).2 = 1 := by
        have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
          ((d.qS.associatedLineCore d.χ).localTriv (idx b₀)) hhb)
          (((d.qS.associatedLineCore d.χ).localTriv (idx b₀)).symmₗ ℝ b 1)
        rw [← hlin, Trivialization.linearMapAt_symmₗ _ hhb]
      rw [hl1, mul_one] at hpair
      rw [← hpair, ← d.annihilatorDualPairing_dualFiberEquiv b]
      rw [LinearEquiv.apply_symm_apply, annihilatorDualPairing_apply]
    dsimp only [annihilatorDualActAux, Pi.mul_apply, Pi.div_apply]
    have hD₀ : (eD₀ p.2).2 = (trivializationAt ℝ d.AnnihilatorDual c₀ ⟨p.2.proj, p.2.2⟩).2 := rfl
    rw [hD₀, heval_triv c₀' (p.1 • p.2.proj) hp₁, heval_triv c₀ p.2.proj hp₂]
    let v : d.AnnihilatorLine p.2.proj :=
      inv_smul_smul p.1 p.2.proj ▸ actL.actFiber p.1⁻¹ (p.1 • p.2.proj) (s₀' (p.1 • p.2.proj)).2
    have hv_eq : v = ((eL₀ ⟨p.2.proj, v⟩).2 / (eL₀ (s₀ p.2.proj)).2) • (s₀ p.2.proj).2 := by
      have hlin1 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL₀ hp₃) v
      have hlin2 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL₀ hp₃)
        (s₀ p.2.proj).2
      have hcoord : eL₀.linearMapAt ℝ p.2.proj v =
          eL₀.linearMapAt ℝ p.2.proj
            (((eL₀ ⟨p.2.proj, v⟩).2 / (eL₀ (s₀ p.2.proj)).2) • (s₀ p.2.proj).2) := by
        rw [map_smul, hlin1, hlin2, smul_eq_mul, div_mul_cancel₀ _ hq₀p]
      have hsym := congrArg (eL₀.symmₗ ℝ p.2.proj) hcoord
      rwa [Trivialization.symmₗ_linearMapAt eL₀ hp₃,
        Trivialization.symmₗ_linearMapAt eL₀ hp₃] at hsym
    have hact_mk : (⟨p.2.proj, v⟩ : TotalSpace ℝ d.AnnihilatorLine) =
        actL.act p.1⁻¹ (s₀' (p.1 • p.2.proj)) := by
      rw [← actL.mk_actFiber]
      refine TotalSpace.ext (inv_smul_smul p.1 p.2.proj).symm ?_
      exact eqRec_heq _ _
    change p.2.2.toLinearMap v =
      p.2.2.toLinearMap (s₀ p.2.proj).2 *
        ((eL₀ (actL.act p.1⁻¹ (s₀' (p.1 • p.2.proj)))).2 / (eL₀ (s₀ p.2.proj)).2)
    rw [hv_eq, map_smul, smul_eq_mul, ← hact_mk, mul_comm]

/-! #### Quotient line bundles `𝒟⁰ / G → K₂`, `(𝒟⁰)* / G → K₂`, and direct Theorem 5.4 -/

/-- The primal quotient line bundle `𝒟⁰ / G → C / G = K₂` (`main.tex:1519`, Theorem 5.4). -/
abbrev AnnihilatorQuotientLine : K₂ → Type _ :=
  SmoothActionQuotient.LocalQuotientLine
    (d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv)

/-- The dual quotient line bundle `(𝒟⁰)* / G → C / G = K₂` (`main.tex:1519`, Theorem 5.4). -/
abbrev AnnihilatorQuotientDualLine : K₂ → Type _ :=
  SmoothActionQuotient.LocalQuotientLine
    (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv)

/-- Canonical `EquivariantLineBundleQuotient` for `(𝒟⁰)* → C` over `q_C : C → K₂` onto
`(𝒟⁰)* / G → K₂`. -/
def equivariantAnnihilatorDualQuotient :
    EquivariantLineBundleQuotient q_C d.AnnihilatorDual
      (d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv) :=
  SmoothActionQuotient.localToEquivariantLineBundleQuotient
    (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv)

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] in
@[simp] theorem equivariantAnnihilatorDualQuotient_sectionAction :
    (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).sectionAction =
      SmoothActionQuotient.localSectionAction
        (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv) := by
  rw [equivariantAnnihilatorDualQuotient,
    SmoothActionQuotient.localToEquivariantLineBundleQuotient_sectionAction]

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] in
theorem equivariantAnnihilatorDualQuotient_liftSection_localSection
    (s : Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯) (k : K₂) :
    ((trivializationAt ℝ d.AnnihilatorDual (q_C.localSection k k))
      ⟨q_C.localSection k k,
        ((d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection s)
          (q_C.localSection k k)⟩).2 =
      (((SmoothActionQuotient.localQuotientLineCore
        (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv)).localTriv k)
          ⟨k, s k⟩).2 :=
  SmoothActionQuotient.localToEquivariantLineBundleQuotient_liftSection_localSection _ s k

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] in
/-- Pointwise intertwining between `contactDualSectionAction` on `q_S.AssociatedDualLine χ` and
`localSectionAction` on `(𝒟⁰)*`. -/
theorem associatedDualEquivAnnihilatorDual_sectionAction (g : G)
    (h : Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) :
    ((SmoothActionQuotient.localSectionAction
        (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv) g :
        Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯)
        (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm h)) =
      d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
        ((contactDualSectionAction d.qS d.χ g :
          Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ →ₗ[ℝ]
            Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) h) := by
  let actL := d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
  let actD := d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
  refine ContMDiffSection.ext fun c ↦ AnnihilatorDual.ext <| LinearMap.ext fun w ↦ ?_
  obtain ⟨x, rfl⟩ := d.qS.surjective_proj c
  have hw_span : ∃ r : ℝ, w = r • d.annihilatorAt x := by
    let e := d.associatedLineFiberEquiv (d.qS.proj x)
    let u := e.symm w
    let eL := (d.qS.associatedLineCore d.χ).localTriv (d.qS.proj x)
    have hx_mem : d.qS.proj x ∈ d.qS.trivOpen (d.qS.proj x) := d.qS.mem_trivOpen_self _
    have hx_base : d.qS.proj x ∈ eL.baseSet := by
      rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hx_mem
    let t := (eL ⟨d.qS.proj x, u⟩).2
    have hcoord1 : (eL ⟨d.qS.proj x, d.qS.associatedLineMk d.χ x 1⟩).2 ≠ 0 := by
      rw [d.qS.associatedLineCore_localTriv_mk d.χ hx_mem 1, mul_one]
      exact d.χ.eval_ne_zero _
    let s := t / (eL ⟨d.qS.proj x, d.qS.associatedLineMk d.χ x 1⟩).2
    have hu_eq : u = s • d.qS.associatedLineMk d.χ x 1 := by
      have hl : eL.linearMapAt ℝ (d.qS.proj x) u = t :=
        congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hx_base) u
      have hr : eL.linearMapAt ℝ (d.qS.proj x) (s • d.qS.associatedLineMk d.χ x 1) = t := by
        rw [map_smul, congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hx_base) _,
          smul_eq_mul, div_mul_cancel₀ _ hcoord1]
      have hsym := congrArg (eL.symmₗ ℝ (d.qS.proj x)) (hl.trans hr.symm)
      rwa [Trivialization.symmₗ_linearMapAt eL hx_base,
        Trivialization.symmₗ_linearMapAt eL hx_base] at hsym
    refine ⟨s, ?_⟩
    calc w = e u := (e.apply_symm_apply w).symm
      _ = s • e (d.qS.associatedLineMk d.χ x 1) := by rw [hu_eq, map_smul]
      _ = s • d.annihilatorAt x := by rw [d.associatedLineFiberEquiv_associatedLineMk, one_smul]
  obtain ⟨r, rfl⟩ := hw_span
  simp only [map_smul, smul_eq_mul]
  congr 1
  have hlhs : ((SmoothActionQuotient.localSectionAction actD g :
      Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯)
      (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm h) (d.qS.proj x)).toLinearMap
        (d.annihilatorAt x) =
      (d.qS.sectionToHomogeneousFun d.χ h).1 (g⁻¹ • x) := by
    let hA := d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm h
    have heq_f : ((SmoothActionQuotient.localSectionAction actD g :
        Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯) hA
          (d.qS.proj x)).toLinearMap (d.annihilatorAt x) =
        (hA (g⁻¹ • d.qS.proj x)).toLinearMap
          (inv_smul_smul g (g⁻¹ • d.qS.proj x) ▸
            actL.actFiber g⁻¹ (g • (g⁻¹ • d.qS.proj x)) ((smul_inv_smul g (d.qS.proj x)).symm ▸
              d.annihilatorAt x)) := by
      have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (b : d.AnnihilatorDual c₁)
          (v : d.AnnihilatorLine c₂), (hc ▸ b).toLinearMap v = b.toLinearMap (hc.symm ▸ v) := by
        rintro _ _ rfl _ _; rfl
      rw [SmoothActionQuotient.localSectionAction_apply]
      change ((smul_inv_smul g (d.qS.proj x)) ▸
          actD.actFiber g (g⁻¹ • d.qS.proj x) (hA (g⁻¹ • d.qS.proj x))).toLinearMap
            (d.annihilatorAt x) = _
      rw [hcast]
      have hactFiber_eq (w : d.AnnihilatorLine (g • (g⁻¹ • d.qS.proj x))) :
          (actD.actFiber g (g⁻¹ • d.qS.proj x) (hA (g⁻¹ • d.qS.proj x))).toLinearMap w =
            (hA (g⁻¹ • d.qS.proj x)).toLinearMap
              (inv_smul_smul g (g⁻¹ • d.qS.proj x) ▸
                actL.actFiber g⁻¹ (g • (g⁻¹ • d.qS.proj x)) w) := by
        have hmk := actD.mk_actFiber g (g⁻¹ • d.qS.proj x) (hA (g⁻¹ • d.qS.proj x))
        have hact : actD.act g ⟨g⁻¹ • d.qS.proj x, hA (g⁻¹ • d.qS.proj x)⟩ =
            d.annihilatorDualActAux q_C actL g
              ⟨g⁻¹ • d.qS.proj x, hA (g⁻¹ • d.qS.proj x)⟩ := rfl
        rw [hact] at hmk
        have hfib := eq_of_heq (TotalSpace.mk.inj hmk).2
        rw [hfib]
        rfl
      exact hactFiber_eq _
    have heqv := d.annihilatorCotangentLift_annihilatorAt q_C hcomm hsig_inv hΔ_inv g⁻¹ x
    have hcast_v : (inv_smul_smul g (g⁻¹ • d.qS.proj x) ▸
        actL.actFiber g⁻¹ (g • (g⁻¹ • d.qS.proj x))
          ((smul_inv_smul g (d.qS.proj x)).symm ▸ d.annihilatorAt x) :
        d.AnnihilatorLine (g⁻¹ • d.qS.proj x)) =
        (hcomm g⁻¹ x) ▸ d.annihilatorAt (g⁻¹ • x) := by
      have h1 : (⟨g⁻¹ • d.qS.proj x, inv_smul_smul g (g⁻¹ • d.qS.proj x) ▸
          actL.actFiber g⁻¹ (g • (g⁻¹ • d.qS.proj x))
            ((smul_inv_smul g (d.qS.proj x)).symm ▸ d.annihilatorAt x)⟩ :
          TotalSpace ℝ d.AnnihilatorLine) =
          actL.act g⁻¹ ⟨d.qS.proj x, d.annihilatorAt x⟩ := by
        have ha : (⟨g • (g⁻¹ • d.qS.proj x),
            (smul_inv_smul g (d.qS.proj x)).symm ▸ d.annihilatorAt x⟩ :
            TotalSpace ℝ d.AnnihilatorLine) = ⟨d.qS.proj x, d.annihilatorAt x⟩ := by
          refine TotalSpace.ext (smul_inv_smul g _) ?_
          exact eqRec_heq _ _
        rw [← ha, ← actL.mk_actFiber]
        refine TotalSpace.ext (inv_smul_smul g _).symm ?_
        exact eqRec_heq _ _
      rw [heqv] at h1
      exact eq_of_heq (TotalSpace.mk.inj (h1.trans (by
        refine TotalSpace.ext (hcomm g⁻¹ x) ?_
        exact (eqRec_heq (hcomm g⁻¹ x) _).symm))).2
    rw [heq_f, hcast_v]
    have hpair : (⟨g⁻¹ • d.qS.proj x, hA (g⁻¹ • d.qS.proj x)⟩ :
        TotalSpace ℝ d.AnnihilatorDual) =
        ⟨d.qS.proj (g⁻¹ • x), hA (d.qS.proj (g⁻¹ • x))⟩ :=
      congrArg (fun c' ↦ (⟨c', hA c'⟩ : TotalSpace ℝ d.AnnihilatorDual)) (hcomm g⁻¹ x).symm
    have hrec : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (b : d.AnnihilatorDual c₂),
        b ≍ (hc ▸ b : d.AnnihilatorDual c₁) := by rintro _ _ rfl _; exact HEq.rfl
    have hA_eq : hA (g⁻¹ • d.qS.proj x) = (hcomm g⁻¹ x).symm ▸ hA (d.qS.proj (g⁻¹ • x)) :=
      eq_of_heq ((TotalSpace.mk.inj hpair).2.trans
        (hrec (hcomm g⁻¹ x).symm (hA (d.qS.proj (g⁻¹ • x)))))
    have hev_lin : ∀ {c₁ c₂ : C} (hc : c₂ = c₁) (b : d.AnnihilatorDual c₂)
        (v : d.AnnihilatorLine c₂), (hc.symm ▸ b).toLinearMap (hc ▸ v) = b.toLinearMap v := by
      rintro _ _ rfl _ _; rfl
    rw [hA_eq, hev_lin (hcomm g⁻¹ x), ← one_smul ℝ (d.annihilatorAt (g⁻¹ • x)),
      ← d.associatedLineFiberEquiv_associatedLineMk]
    change (d.dualFiberEquiv (d.qS.proj (g⁻¹ • x)) (h (d.qS.proj (g⁻¹ • x)))).toLinearMap
      (d.associatedLineFiberEquiv (d.qS.proj (g⁻¹ • x))
        (d.qS.associatedLineMk d.χ (g⁻¹ • x) 1)) = _
    rw [show (d.dualFiberEquiv (d.qS.proj (g⁻¹ • x)) (h (d.qS.proj (g⁻¹ • x)))).toLinearMap
        (d.associatedLineFiberEquiv (d.qS.proj (g⁻¹ • x))
          (d.qS.associatedLineMk d.χ (g⁻¹ • x) 1)) =
        d.annihilatorDualPairing (d.qS.proj (g⁻¹ • x))
          (d.dualFiberEquiv (d.qS.proj (g⁻¹ • x)) (h (d.qS.proj (g⁻¹ • x))))
          (d.associatedLineFiberEquiv (d.qS.proj (g⁻¹ • x))
            (d.qS.associatedLineMk d.χ (g⁻¹ • x) 1)) from rfl,
      d.annihilatorDualPairing_dualFiberEquiv]
    exact (d.qS.sectionToHomogeneousFun_apply d.χ h (g⁻¹ • x)).symm
  have hrhs : (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
      ((contactDualSectionAction d.qS d.χ g :
        Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ →ₗ[ℝ]
          Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) h) (d.qS.proj x)).toLinearMap
        (d.annihilatorAt x) =
      (d.qS.sectionToHomogeneousFun d.χ h).1 (g⁻¹ • x) := by
    rw [← one_smul ℝ (d.annihilatorAt x), ← d.associatedLineFiberEquiv_associatedLineMk]
    change (d.dualFiberEquiv (d.qS.proj x)
        (((contactDualSectionAction d.qS d.χ g :
          Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ →ₗ[ℝ]
            Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) h) (d.qS.proj x))).toLinearMap
      (d.associatedLineFiberEquiv (d.qS.proj x) (d.qS.associatedLineMk d.χ x 1)) = _
    rw [show (d.dualFiberEquiv (d.qS.proj x)
          (((contactDualSectionAction d.qS d.χ g :
            Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ →ₗ[ℝ]
              Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) h) (d.qS.proj x))).toLinearMap
          (d.associatedLineFiberEquiv (d.qS.proj x) (d.qS.associatedLineMk d.χ x 1)) =
        d.annihilatorDualPairing (d.qS.proj x)
          (d.dualFiberEquiv (d.qS.proj x)
            (((contactDualSectionAction d.qS d.χ g :
              Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ →ₗ[ℝ]
                Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯) h) (d.qS.proj x)))
          (d.associatedLineFiberEquiv (d.qS.proj x)
            (d.qS.associatedLineMk d.χ x 1)) from rfl,
      d.annihilatorDualPairing_dualFiberEquiv,
      ← d.qS.sectionToHomogeneousFun_apply d.χ _ x]
    exact sectionToHomogeneousFun_contactDualSectionAction d.qS d.χ g h x
  exact hlhs.trans hrhs.symm

omit [FiniteDimensional ℝ EK₂] in
/-- Compatibility of `d.annihilatorKirillovBracket` with the `G`-equivariant quotient
`(𝒟⁰)* → (𝒟⁰)* / G` (Theorem 5.4 part 2, `main.tex:1538-1544`). -/
theorem isCompatibleKirillov_annihilator [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C] :
    (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).IsCompatibleKirillov
      d.annihilatorKirillovBracket := by
  rw [EquivariantLineBundleQuotient.isCompatibleKirillov_iff]
  refine ⟨d.isKirillovBracket_annihilatorKirillovBracket, fun {h₁ h₂} hh₁ hh₂ ↦ ?_⟩
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
    equivariantAnnihilatorDualQuotient,
    SmoothActionQuotient.localToEquivariantLineBundleQuotient_sectionAction]
  intro g
  change ((SmoothActionQuotient.localSectionAction
      (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv) g :
      Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯)
      (d.annihilatorKirillovBracket h₁ h₂)) =
    d.annihilatorKirillovBracket h₁ h₂
  let h₁' := d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv h₁
  let h₂' := d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv h₂
  have hh₁' : h₁ = d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm h₁' :=
    (LinearEquiv.symm_apply_apply _ _).symm
  have hh₂' : h₂ = d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm h₂' :=
    (LinearEquiv.symm_apply_apply _ _).symm
  have heq1 : d.annihilatorKirillovBracket h₁ h₂ =
      d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
        (d.hSymp.isPoissonScalingAction.paperKirillovBracket h₁' h₂') := by
    have heq := (SmoothLineBundleEquiv.isKirillovEquiv_iff _ _ _).mp
      d.isKirillovEquiv_annihilatorKirillovBracket h₁ h₂
    exact (LinearEquiv.eq_symm_apply _).mpr heq.symm
  rw [heq1, d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g]
  congr 1
  have hcompat : (equivariantContactQuotient d.qS q_C hcomm d.χ).IsCompatibleKirillov
      d.hSymp.isPoissonScalingAction.paperKirillovBracket := by
    rw [EquivariantLineBundleQuotient.isCompatibleKirillov_iff]
    refine ⟨d.hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket,
      fun {a b} ha hb ↦ ?_⟩
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantContactQuotient_sectionAction, contactDualSectionAction_fixed_iff]
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantContactQuotient_sectionAction, contactDualSectionAction_fixed_iff] at ha hb
    intro g₁ x
    rw [d.hSymp.isPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket]
    set F₁ := (d.qS.sectionToHomogeneousFun d.χ a).1
    set F₂ := (d.qS.sectionToHomogeneousFun d.χ b).1
    have hF₁ : F₁.comp (smulMap g₁) = F₁ := ContMDiffMap.ext fun y ↦ by
      rw [ContMDiffMap.comp_apply, smulMap_apply]; exact ha g₁ y
    have hF₂ : F₂.comp (smulMap g₁) = F₂ := ContMDiffMap.ext fun y ↦ by
      rw [ContMDiffMap.comp_apply, smulMap_apply]; exact hb g₁ y
    have hscale : SmoothForm.mpullback (fun y : S ↦ g₁ • y) (contMDiff_const_smul g₁) d.sig =
        (1 : ℝ) • d.sig := by
      rw [one_smul]; exact hsig_inv g₁
    have hX := mfderiv_smul_hamiltonianVectorField_comp d.sig
      d.hSymp.isSymplectic.isNondegenerate g₁ 1 hscale F₂ x
    rw [hF₂, one_smul] at hX
    simp only [SmoothTwoForm.symplecticPoissonBracket_apply,
      d.hSymp.isSymplectic.isNondegenerate.poissonBracket_eq_mvfderiv]
    have hchain := mvfderiv_comp_apply x
      (F₁.contMDiff.mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) g₁) x).mdifferentiableAt (by simp))
      (d.sig.hamiltonianVectorField F₂ x)
    have hf1_eq : ⇑F₁ ∘ (fun y : S ↦ g₁ • y) = ⇑(F₁.comp (smulMap g₁)) := by funext y; simp
    rw [← hX, ← hchain, hf1_eq, hF₁]
  have hq₁ : (equivariantContactQuotient d.qS q_C hcomm d.χ).IsEquivariantSection h₁' := by
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantContactQuotient_sectionAction]
    intro g₀
    apply d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm.injective
    rw [← d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g₀, ← hh₁']
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantAnnihilatorDualQuotient,
      SmoothActionQuotient.localToEquivariantLineBundleQuotient_sectionAction] at hh₁
    exact hh₁ g₀
  have hq₂ : (equivariantContactQuotient d.qS q_C hcomm d.χ).IsEquivariantSection h₂' := by
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantContactQuotient_sectionAction]
    intro g₀
    apply d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm.injective
    rw [← d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g₀, ← hh₂']
    rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
      equivariantAnnihilatorDualQuotient,
      SmoothActionQuotient.localToEquivariantLineBundleQuotient_sectionAction] at hh₂
    exact hh₂ g₀
  rw [EquivariantLineBundleQuotient.isCompatibleKirillov_iff] at hcompat
  have heqv_out := hcompat.2 hq₁ hq₂
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
    equivariantContactQuotient_sectionAction] at heqv_out
  exact heqv_out g

/-- Direct reduced Kirillov bracket `[\cdot,\cdot]_{(\mathcal{D}^o)^*/G}` on sections of
`(𝒟⁰)* / G → C / G` (Theorem 5.4 part 2, `main.tex:1538-1544`). -/
def annihilatorQuotientKirillovBracket [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C] :
    Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯ →ₗ[ℝ]
      Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯ →ₗ[ℝ]
        Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯ :=
  (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).reducedKirillovBracket
    (d.isCompatibleKirillov_annihilator q_C hcomm hsig_inv hΔ_inv)

omit [FiniteDimensional ℝ EK₂] in
@[simp] theorem liftSection_annihilatorQuotientKirillovBracket
    [T2Space S] [BoundarylessManifold IM S] [T2Space C] [BoundarylessManifold IC C]
    (s₁ s₂ : Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯) :
    (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection
        (d.annihilatorQuotientKirillovBracket q_C hcomm hsig_inv hΔ_inv s₁ s₂) =
      d.annihilatorKirillovBracket
        ((d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection s₁)
        ((d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection s₂) :=
  (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv
      hΔ_inv).liftSection_reducedKirillovBracket
    (d.isCompatibleKirillov_annihilator q_C hcomm hsig_inv hΔ_inv) s₁ s₂

/-- `d.annihilatorQuotientKirillovBracket` satisfies `IsKirillovBracket` (`main.tex:1538-1544`). -/
theorem isKirillovBracket_annihilatorQuotientKirillovBracket
    [T2Space S] [BoundarylessManifold IM S] [T2Space C] [BoundarylessManifold IC C]
    [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂] :
    IsKirillovBracket (d.annihilatorQuotientKirillovBracket q_C hcomm hsig_inv hΔ_inv) :=
  (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv
      hΔ_inv).isKirillovBracket_reducedKirillovBracket
    (d.isCompatibleKirillov_annihilator q_C hcomm hsig_inv hΔ_inv)

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] in
/-- When `d.H` is `G`-invariant, `d.annihilatorReducedSection` is `G`-equivariant on `(𝒟⁰)*`. -/
theorem isEquivariantSection_annihilatorReducedSection
    (hH_inv : ∀ (g : G) (x : S), d.H (g • x) = d.H x) :
    (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).IsEquivariantSection
      d.annihilatorReducedSection := by
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
    equivariantAnnihilatorDualQuotient,
    SmoothActionQuotient.localToEquivariantLineBundleQuotient_sectionAction]
  intro g
  change ((SmoothActionQuotient.localSectionAction
      (d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv) g :
      Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯)
      (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
        (d.qS.homogeneousToSectionFun d.χ ⟨d.H, d.hSymp.hamiltonian_mem⟩))) =
    d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm
      (d.qS.homogeneousToSectionFun d.χ ⟨d.H, d.hSymp.hamiltonian_mem⟩)
  rw [d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g]
  congr 1
  apply (d.qS.homogeneousFunctionsEquivSections d.χ).symm.injective
  apply Subtype.ext; ext x
  rw [d.qS.homogeneousFunctionsEquivSections_symm_apply,
    d.qS.homogeneousFunctionsEquivSections_symm_apply,
    sectionToHomogeneousFun_contactDualSectionAction,
    d.qS.sectionToHomogeneousFun_homogeneousToSectionFun,
    hH_inv g⁻¹ x]

/-- Direct reduced Hamiltonian section `h_H^G ∈ Γ((𝒟⁰)*/G)` induced by `d.H`
(Theorem 5.4 part 3, `main.tex:1545-1551`). -/
def annihilatorQuotientReducedSection
    (hH_inv : ∀ (g : G) (x : S), d.H (g • x) = d.H x) :
    Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv⟯ :=
  (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).descendSection
    d.annihilatorReducedSection
    (d.isEquivariantSection_annihilatorReducedSection q_C hcomm hsig_inv hΔ_inv hH_inv)

omit [FiniteDimensional ℝ EK₂] [ContMDiffSMul IG IM ∞ G S] in
@[simp] theorem liftSection_annihilatorQuotientReducedSection
    (hH_inv : ∀ (g : G) (x : S), d.H (g • x) = d.H x) :
    (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection
        (d.annihilatorQuotientReducedSection q_C hcomm hsig_inv hΔ_inv hH_inv) =
      d.annihilatorReducedSection :=
  (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv).liftSection_descendSection _ _

/-- **Direct Theorem 5.4 part 3 (`main.tex:1545-1551`)**: the Hamiltonian vector field
`X_H^sig` on `S` is `(q_C.proj ∘ d.qS.proj)`-projectable onto the Kirillov symbol vector field
`X_{h_H^G}` on `C / G = K₂` computed directly in `(𝒟⁰)* / G`. -/
theorem mfderiv_comp_scalingThenStd_annihilator
    [T2Space S] [BoundarylessManifold IM S] [T2Space C] [BoundarylessManifold IC C]
    [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂]
    (hH_inv : ∀ (g : G) (x : S), d.H (g • x) = d.H x) (x : S) :
    mfderiv IM IK₂ (q_C.proj ∘ d.qS.proj) x (d.sig.hamiltonianVectorField d.H x) =
      (d.isKirillovBracket_annihilatorQuotientKirillovBracket q_C hcomm hsig_inv
          hΔ_inv).symbolVectorField
        (d.annihilatorQuotientReducedSection q_C hcomm hsig_inv hΔ_inv hH_inv)
        (q_C.proj (d.qS.proj x)) := by
  have hchain := mfderiv_comp (I := IM) (I' := IC) (I'' := IK₂) x
    (q_C.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp))
    (d.qS.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp))
  rw [hchain, ContinuousLinearMap.comp_apply,
    d.mfderiv_proj_hamiltonian_eq_annihilatorSymbol x]
  exact (d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv
      hΔ_inv).mfderiv_proj_symbolVectorField
    (d.isCompatibleKirillov_annihilator q_C hcomm hsig_inv hΔ_inv)
    (d.isEquivariantSection_annihilatorReducedSection q_C hcomm hsig_inv hΔ_inv hH_inv)
    (d.qS.proj x)

end CotangentLiftInvariant

end AnnihilatorQuotientReduction

end SymplecticScalingBundleData

end Papers.arxiv_2307_04177

