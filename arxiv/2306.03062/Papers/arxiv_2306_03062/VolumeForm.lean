module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.Counterexamples
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Darboux.Basis

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Orientation.TopForm

/-!
# Even Horizontal Rank, Non-Vanishing Volume Form, and Orientability

Formalizes the horizontal even-rank property `dim f(T_x M) = 2n` (`main.tex:129`), the nowhere-zero
top-degree differential form `η^1 ∧ … ∧ η^p ∧ Φ^n ≠ 0` (`main.tex:293`), and orientability of
finite-dimensional metric weak para-`f`-manifolds (`main.tex:295`), together with non-degenerate
smooth-manifold witnesses for Remarks 1.2–1.3 and `TauCeti` paracontact and orientation bridges,
from Vladimir Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062v1`).
-/

public section

open Bundle FiberBundle Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

namespace MetricWeakParaF

section EvenRankAndVolume

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-! ### 1. Symplectic Restriction of `Φ` to `f(TM)` and Even Horizontal Rank -/

/-- The fundamental `2`-form `Φ_x` restricted to `f(T_x M)` is a `TauCeti.SymplecticForm`. -/
def phiSymp (x : M) : TauCeti.SymplecticForm (S.imgDist x) where
  toBilinForm :=
    { toFun := fun u ↦
        { toFun := fun v ↦ S.Phi x u.1 v.1
          map_add' := fun v w ↦ by simp [Phi_def, map_add]
          map_smul' := fun c v ↦ by simp [Phi_def, map_smul] }
      map_add' := fun u w ↦ by ext v; simp [Phi_def, map_add]
      map_smul' := fun c u ↦ by ext v; simp [Phi_def, map_smul] }
  isAlt u := S.Phi_self x u.1
  nondegenerate := by
    have hsepL : ∀ u : S.imgDist x, (∀ v : S.imgDist x, S.Phi x u.1 v.1 = 0) → u = 0 := by
      intro u hu
      ext
      refine (S.metric.nondegenerate x).1 u.1 fun w ↦ ?_
      change S.metric x u.1 w = 0
      rw [← S.horizProj_add_vertProj x w, map_add]
      have hvert : S.metric x u.1 (S.vertProj x w) = 0 := by
        refine S.metric_eq_zero_of_mem_imgDist_kerDist x u.2 ?_
        rw [kerDist_def, S.ker_f_eq_span_ξ, vertProj_apply]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hhor : S.metric x u.1 (S.horizProj x w) = 0 := by
        obtain ⟨z, hz⟩ := S.mem_range_f_of_forall_η_eq_zero x fun i ↦ S.η_horizProj x i w
        have hz' : S.horizProj x z ∈ S.imgDist x :=
          (S.mem_imgDist_iff x (S.horizProj x z)).mpr fun i ↦ S.η_horizProj x i z
        have hfz' : S.f x (S.horizProj x z) = S.horizProj x w := (S.f_horizProj x z).trans hz
        rw [← hfz', ← Phi_def]
        exact hu ⟨S.horizProj x z, hz'⟩
      rw [hhor, hvert, add_zero]
    exact ⟨hsepL, fun v hv ↦ hsepL v fun u ↦ by
      rw [S.Phi_skew]
      exact neg_eq_zero.mpr (hv u)⟩

/-- Unconditionally on any finite-dimensional metric weak para-`f`-manifold, `dim f(T_x M)` is
even (`main.tex:129`). -/
theorem even_finrank_imgDist (x : M) : ∃ n : ℕ, Module.finrank ℝ (S.imgDist x) = 2 * n := by
  obtain ⟨n, b, _⟩ := TauCeti.SymplecticForm.exists_isDarbouxBasis (S.phiSymp x)
  have hcard := Module.finrank_eq_card_basis b
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcard
  exact ⟨n, hcard⟩

omit [FiniteDimensional ℝ E] in
/-- Dimension of `ker f_x`: `dim ker f_x = p`. -/
theorem finrank_kerDist (x : M) : Module.finrank ℝ (S.kerDist x) = p := by
  rw [kerDist_def, S.ker_f_eq_span_ξ, finrank_span_eq_card (S.linearIndependent_ξ x),
    Fintype.card_fin]

/-- When `dim M = p + 2n`, the horizontal distribution `f(TM)` has constant rank `2n`
(`main.tex:129`). -/
theorem finrank_imgDist_eq_two_mul {n : ℕ} (hdim : Module.finrank ℝ E = p + 2 * n) (x : M) :
    Module.finrank ℝ (S.imgDist x) = 2 * n := by
  have hadd := Submodule.finrank_add_eq_of_isCompl (S.isCompl_imgDist_kerDist x)
  rw [S.finrank_kerDist x] at hadd
  change Module.finrank ℝ (S.imgDist x) + p = Module.finrank ℝ E at hadd
  rw [hdim] at hadd
  omega

/-! ### 2. Top-Degree Form `η^1 ∧ … ∧ η^p ∧ Φ^n ≠ 0` and Orientability (`main.tex:293-295`) -/

/-- Partial wedge product `η^0 ∧ … ∧ η^{m-1}` of the first `m` characteristic `1`-forms. -/
def etaPrefix : (m : ℕ) → SmoothForm I M ℝ m
  | 0 => SmoothForm.ofFunction ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩
  | m + 1 =>
    if hm : m < p then
      (etaPrefix m).wedge (S.etaForm ⟨m, hm⟩)
    else
      0

/-- The canonical top-degree smooth form `η^0 ∧ … ∧ η^{p-1} ∧ Φ^n` (`main.tex:293`). -/
def volumeForm (n : ℕ) : SmoothForm I M ℝ (p + 2 * n) :=
  (S.etaPrefix p).wedge (S.PhiForm.wedgePow n)

end EvenRankAndVolume

private theorem fin_append_assoc {α : Type*} {m l : ℕ} (u : Fin (m + 1) → α) (w : Fin l → α) :
    (Fin.append u w ∘ Fin.cast (Nat.add_assoc m 1 l).symm) =
      Fin.append (fun a : Fin m ↦ u a.castSucc)
        (fun r : Fin (1 + l) ↦
          Matrix.vecCons (u (Fin.last m)) w (r.cast (by omega : 1 + l = Nat.succ l))) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · have hidx : (Fin.castAdd (1 + l) a).cast (Nat.add_assoc m 1 l).symm =
        Fin.castAdd l a.castSucc := by
      ext; rfl
    simp only [Function.comp_apply, hidx, Fin.append_left]
  · rcases b with ⟨_ | r, hr⟩
    · have hidx : (Fin.natAdd m (⟨0, hr⟩ : Fin (1 + l))).cast (Nat.add_assoc m 1 l).symm =
          Fin.castAdd l (Fin.last m) := by
        ext; simp [Fin.natAdd, Fin.castAdd]
      have hcast : ((⟨0, hr⟩ : Fin (1 + l)).cast (by omega : 1 + l = Nat.succ l)) = 0 := by
        ext; rfl
      simp only [Function.comp_apply, hidx, Fin.append_left, Fin.append_right, hcast,
        Matrix.cons_val_zero]
    · let r' : Fin l := ⟨r, by omega⟩
      have hidx : (Fin.natAdd m (⟨r + 1, hr⟩ : Fin (1 + l))).cast (Nat.add_assoc m 1 l).symm =
          Fin.natAdd (m + 1) r' := by
        ext; simp [Fin.natAdd, r']; omega
      have hcast : ((⟨r + 1, hr⟩ : Fin (1 + l)).cast (by omega : 1 + l = Nat.succ l)) =
          r'.succ := by
        ext; rfl
      simp only [Function.comp_apply, hidx, Fin.append_right, hcast, Matrix.cons_val_succ]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

private theorem etaPrefix_wedge_apply {l : ℕ} (ψ : SmoothForm I M ℝ l) (x : M) :
    ∀ (m : ℕ), m ≤ p → ∀ (u : Fin m → TangentSpace I x) (w : Fin l → TangentSpace I x),
      (∀ (a : Fin m) (j : Fin p), S.η j x (u a) = if a.1 = j.1 then 1 else 0) →
      (∀ (j : Fin p) (r : Fin l), j.1 < m → S.η j x (w r) = 0) →
      ((S.etaPrefix m).wedge ψ).1 x (Fin.append u w) = ψ.1 x w
  | 0, _, u, w, _, _ => by
    simp only [etaPrefix]
    rw [SmoothForm.wedge_def, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    have hf1 : (SmoothForm.ofFunction (I := I) ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩).1 x 0 = 1 := by
      have h := congrFun
        (SmoothForm.ofFunction_apply_zero (I := I) ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩) x
      exact h
    rw [hf1, ContinuousLinearMap.mul_apply', one_mul]
    congr 1
    ext i
    have hidx : i.cast (zero_add l).symm = Fin.natAdd 0 i := by ext; simp [Fin.natAdd]
    rw [Function.comp_apply, hidx]
    exact Fin.append_right u w i
  | m + 1, hm, u, w, hu, hw => by
    have hm_lt : m < p := hm
    have hm_le : m ≤ p := Nat.le_of_lt hm_lt
    have heq_pre : S.etaPrefix (m + 1) = (S.etaPrefix m).wedge (S.etaForm ⟨m, hm_lt⟩) :=
      dite_eq_left hm_lt
    rw [heq_pre, SmoothForm.wedge_assoc_apply, fin_append_assoc]
    let u' : Fin m → TangentSpace I x := fun a ↦ u a.castSucc
    let v0 : TangentSpace I x := u (Fin.last m)
    let w' : Fin (1 + l) → TangentSpace I x :=
      fun r ↦ Matrix.vecCons v0 w (r.cast (by omega : 1 + l = Nat.succ l))
    have ih := etaPrefix_wedge_apply ((S.etaForm ⟨m, hm_lt⟩).wedge ψ) x m hm_le u' w'
      (fun a j ↦ hu a.castSucc j)
      (fun j r hj ↦ by
        dsimp [w']
        refine Fin.cases ?_ (fun r' ↦ hw j r' (by omega))
          (r.cast (by omega : 1 + l = Nat.succ l))
        have hlast := hu (Fin.last m) j
        have hne : (Fin.last m).1 ≠ j.1 := by simp; omega
        rw [Matrix.cons_val_zero]
        split_ifs at hlast with h
        · exact absurd h hne
        · exact hlast)
    rw [ih, SmoothForm.wedge_def, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    have hpw := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      ((S.etaForm ⟨m, hm_lt⟩).1 x) (ψ.1 x) v0 w fun r ↦ by
        rw [S.etaForm_apply]
        exact hw ⟨m, hm_lt⟩ r (Nat.lt_succ_self m)
    trans ((ContinuousLinearMap.mul ℝ ℝ) ((S.etaForm ⟨m, hm_lt⟩).1 x ![v0])) (ψ.1 x w)
    · rw [← hpw]; rfl
    · have h1 := hu (Fin.last m) ⟨m, hm_lt⟩
      simp only [Fin.val_last, ↓reduceIte] at h1
      rw [ContinuousLinearMap.mul_apply', S.etaForm_apply]
      change S.η ⟨m, hm_lt⟩ x (u (Fin.last m)) * ψ.1 x w = ψ.1 x w
      rw [h1, one_mul]

/-- Evaluation of `S.volumeForm n` on `(ξ_0, …, ξ_{p-1})` appended with a Darboux basis of
`f(T_x M)` equals `n!`. -/
theorem volumeForm_apply_darboux {n : ℕ} {x : M}
    {b : Module.Basis (Fin n × Fin 2) ℝ (S.imgDist x)} (hb : (S.phiSymp x).IsDarbouxBasis b) :
    (S.volumeForm n).1 x
      (Fin.append (fun i : Fin p ↦ S.ξ i x)
        (fun r : Fin (2 * n) ↦
          (b (finProdFinEquiv.symm (r.cast (mul_comm 2 n))) : TangentSpace I x))) =
      (n.factorial : ℝ) := by
  let u : Fin p → TangentSpace I x := fun i ↦ S.ξ i x
  let w : Fin (2 * n) → TangentSpace I x :=
    fun r ↦ (b (finProdFinEquiv.symm (r.cast (mul_comm 2 n))) : TangentSpace I x)
  have hpre := S.etaPrefix_wedge_apply (S.PhiForm.wedgePow n) x p le_rfl u w
    (fun a j ↦ by
      rw [S.η_apply_ξ]
      by_cases h : a.1 = j.1
      · have haj : j = a := Fin.ext h.symm
        simp [h, haj]
      · have haj : j ≠ a := fun hja ↦ h (congrArg Fin.val hja).symm
        simp [h, haj])
    (fun j r _ ↦
      (S.mem_imgDist_iff x (w r)).mp
        (b (finProdFinEquiv.symm (r.cast (mul_comm 2 n)))).2 j)
  rw [volumeForm, hpre, SmoothForm.wedgePow_apply]
  have hwp := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (S.PhiForm.1 x)
    (fun p2 ↦ (b p2 : TangentSpace I x))
    (fun i j ↦ by rw [S.PhiForm_apply]; exact hb.apply_fst_fst i j)
    (fun i j ↦ by rw [S.PhiForm_apply]; exact hb.apply_fst_snd i j)
  convert hwp using 2

/-- Nowhere vanishing of `η^1 ∧ … ∧ η^p ∧ Φ^n ≠ 0` (`main.tex:293`). -/
theorem volumeForm_ne_zero {n : ℕ} (hdim : Module.finrank ℝ E = p + 2 * n) (x : M) :
    (S.volumeForm n).1 x ≠ 0 := by
  obtain ⟨b, hb⟩ := TauCeti.SymplecticForm.exists_isDarbouxBasis_of_finrank_eq (S.phiSymp x)
    ((S.finrank_imgDist_eq_two_mul hdim x).trans (mul_comm 2 n))
  intro h0
  have hev := S.volumeForm_apply_darboux hb
  rw [h0] at hev
  change (0 : ℝ) = (n.factorial : ℝ) at hev
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hev.symm

/-- Canonical manifold orientation induced by `η^1 ∧ … ∧ η^p ∧ Φ^n ≠ 0` (`main.tex:295`). -/
def orientation {n : ℕ} (hdim : Module.finrank ℝ E = p + 2 * n) :
    TauCeti.Manifold.Orientation I M (Fin (p + 2 * n)) :=
  TauCeti.Manifold.Orientation.ofTopForm hdim (S.volumeForm n).1
    ((S.volumeForm n).isSmoothForm.of_le (by simp)) (S.volumeForm_ne_zero hdim)

section
include S

/-- Every finite-dimensional metric weak para-`f`-manifold is orientable (`main.tex:295`). -/
theorem orientable {n : ℕ} (hdim : Module.finrank ℝ E = p + 2 * n) :
    TauCeti.Orientable I M :=
  { nonempty_orientation :=
      ⟨(hdim.symm ▸ S.orientation hdim :
        TauCeti.Manifold.Orientation I M (Fin (Module.finrank ℝ E)))⟩ }

end

end MetricWeakParaF

/-! ### 3. Non-Degenerate Witnesses for Remarks 1.2–1.3 and Orientability -/

section Witnesses

private def skewPointwiseF : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun u := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-2 * u.ofLp 1, 2 * u.ofLp 0, 0, 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

private def skewPointwiseQ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun u := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-4 * u.ofLp 0, -4 * u.ofLp 1, u.ofLp 2, u.ofLp 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

private def skewPointwiseWitness : WeakAlmostParaFPointwise (EuclideanSpace ℝ (Fin 4)) 2 where
  f := skewPointwiseF
  Q := skewPointwiseQ
  ξ i := EuclideanSpace.basisFun (Fin 4) ℝ ⟨2 + i.1, by omega⟩
  η i :=
    { toFun := fun u ↦ u.ofLp ⟨2 + i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Q_bijective := Function.bijective_iff_has_inverse.mpr
    ⟨fun u ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        ![(-1 / 4) * u.ofLp 0, (-1 / 4) * u.ofLp 1, u.ofLp 2, u.ofLp 3],
      fun u ↦ by ext i; fin_cases i <;> simp [skewPointwiseQ] <;> ring,
      fun u ↦ by ext i; fin_cases i <;> simp [skewPointwiseQ] <;> ring⟩
  f_cube u := by ext i; fin_cases i <;> simp [skewPointwiseF, skewPointwiseQ] <;> ring
  Q_ker u hu := by
    have h0 : (skewPointwiseF u).ofLp 0 = 0 := by rw [hu]; rfl
    have h1 : (skewPointwiseF u).ofLp 1 = 0 := by rw [hu]; rfl
    simp only [skewPointwiseF, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i <;> simp [skewPointwiseQ] <;> linarith
  f_sq u := by
    ext i
    fin_cases i <;>
      simp [skewPointwiseF, skewPointwiseQ, Fin.sum_univ_two, EuclideanSpace.basisFun_apply] <;>
      ring
  η_ξ i j := by fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  η_f i u := by fin_cases i <;> rfl

/-- Concrete non-degenerate witnesses covering Remark 1.2 (`compatibleMetricAt_of_totalSkewFrame`),
Remark 1.3 (`eigenspace_f_decomp_of_posDef_Q`, `finrank_imgDist_eq_two_mul_of_posDef_Q`),
`isNonDegeneratePlane_xi` (`p = 2`), `toParacontactMetric` (`p = 1`), and
`volumeForm_ne_zero` / `orientable` (`main.tex:293-295`). -/
theorem remark_and_volume_witnesses :
    let S2 := example5_1 2 2 two_ne_zero
    let S1 := example5_1 1 1 one_ne_zero
    let x0 : EuclideanSpace ℝ (Fin (2 + 2)) := 0
    (∃ (P : WeakAlmostParaFPointwise (EuclideanSpace ℝ (Fin 4)) 2),
      P.Q ≠ LinearMap.id ∧
      ∃ g : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)),
        g.IsSymm ∧ g.Nondegenerate ∧
        ∀ u v, g (P.f u) (P.f v) = -g u (P.Q v) + ∑ i : Fin 2, P.η i u * P.η i v) ∧
    (let Dpos : Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0) :=
      ⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S2.f x0 - μ • LinearMap.id)
     let Dneg : Submodule ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0) :=
      ⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S2.f x0 + μ • LinearMap.id)
     Dpos ⊓ Dneg = ⊥ ∧ Dpos ⊔ Dneg = S2.imgDist x0 ∧
       Module.finrank ℝ Dpos = Module.finrank ℝ Dneg ∧
       Disjoint (Dpos ⊔ Dneg) (S2.kerDist x0) ∧
       (Dpos ⊔ Dneg) ⊔ S2.kerDist x0 = ⊤ ∧
       Module.finrank ℝ (S2.imgDist x0) = 2 * Module.finrank ℝ Dpos) ∧
    S2.metric.IsNonDegeneratePlane x0 (S2.ξ 0 x0) (S2.ξ 1 x0) ∧
    (S1.toParacontactMetric (0 : EuclideanSpace ℝ (Fin (2 + 1))) (fun u ↦ by
      obtain ⟨hq0, hq1, hqc⟩ := example5_1_Q_coords 1 1 one_ne_zero 0 u
      refine PiLp.ext fun k ↦ ?_
      change ((S1.Q 0 u : EuclideanSpace ℝ (Fin (2 + 1)))).ofLp k =
        (u : EuclideanSpace ℝ (Fin (2 + 1))).ofLp k
      fin_cases k
      · rw [hq0]; ring
      · rw [hq1]; ring
      · exact hqc 0)).etaWedgePhiPow 1 ≠ 0 ∧
    (∀ x, (S2.volumeForm 1).1 x ≠ 0) ∧
    TauCeti.Orientable 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2)))
      (EuclideanSpace ℝ (Fin (2 + 2))) := by
  intro S2 S1 x0
  have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 2))) = 2 + 2 * 1 := by simp
  let b4 : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hQ_ne : skewPointwiseWitness.Q ≠ LinearMap.id := by
    intro h
    have h0 : (skewPointwiseWitness.Q (b4 0)).ofLp 0 = (b4 0).ofLp 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w.ofLp 0) (DFunLike.congr_fun h (b4 0))
    simp [skewPointwiseWitness, skewPointwiseQ, b4, EuclideanSpace.basisFun_apply] at h0
    norm_num at h0
  have hskew : ∀ i j : Fin 4,
      b4.repr (skewPointwiseWitness.f (b4 i)) j =
        -b4.repr (skewPointwiseWitness.f (b4 j)) i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [b4, skewPointwiseWitness, skewPointwiseF, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply]
  let eT : EuclideanSpace ℝ (Fin (2 + 2)) ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0 :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0) :=
    (innerₗ (EuclideanSpace ℝ (Fin (2 + 2)))).compl₁₂ eT.symm.toLinearMap eT.symm.toLinearMap
  have hB_symm : B.IsSymm := ⟨fun u v ↦ real_inner_comm (eT.symm v) (eT.symm u)⟩
  have hB_pos : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0,
      u ≠ 0 → 0 < B u u :=
    fun u hu ↦ real_inner_self_pos.mpr (fun h0 ↦ hu (eT.symm.injective (by simpa using h0)))
  have hQ_coord : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0,
      (eT.symm (S2.Q x0 w)).ofLp 0 = 2 ^ 2 * (eT.symm w).ofLp 0 ∧
      (eT.symm (S2.Q x0 w)).ofLp 1 = 2 ^ 2 * (eT.symm w).ofLp 1 ∧
      (eT.symm (S2.Q x0 w)).ofLp 2 = (eT.symm w).ofLp 2 ∧
      (eT.symm (S2.Q x0 w)).ofLp 3 = (eT.symm w).ofLp 3 := fun w ↦ by
    obtain ⟨h0, h1, hc⟩ := example5_1_Q_coords 2 2 two_ne_zero x0 w
    exact ⟨h0, h1, hc 0, hc 1⟩
  have hQ_symm : ∀ u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0,
      B (S2.Q x0 u) v = B u (S2.Q x0 v) := fun u v ↦ by
    obtain ⟨qu0, qu1, qu2, qu3⟩ := hQ_coord u
    obtain ⟨qv0, qv1, qv2, qv3⟩ := hQ_coord v
    change inner ℝ (eT.symm (S2.Q x0 u)) (eT.symm v) =
      inner ℝ (eT.symm u) (eT.symm (S2.Q x0 v))
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change ∑ x : Fin 4, (eT.symm v).ofLp x * (eT.symm (S2.Q x0 u)).ofLp x =
      ∑ x : Fin 4, (eT.symm (S2.Q x0 v)).ofLp x * (eT.symm u).ofLp x
    rw [Fin.sum_univ_four, Fin.sum_univ_four, qu0, qu1, qu2, qu3, qv0, qv1, qv2, qv3]
    ring
  have hQ_pos : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x0,
      u ≠ 0 → 0 < B (S2.Q x0 u) u := by
    intro u hu
    obtain ⟨qu0, qu1, qu2, qu3⟩ := hQ_coord u
    change 0 < inner ℝ (eT.symm (S2.Q x0 u)) (eT.symm u)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change 0 < ∑ x : Fin 4, (eT.symm u).ofLp x * (eT.symm (S2.Q x0 u)).ofLp x
    rw [Fin.sum_univ_four, qu0, qu1, qu2, qu3]
    have hne : ∃ i : Fin 4, (eT.symm u).ofLp i ≠ 0 := by
      by_contra! h
      exact hu (eT.symm.injective (PiLp.ext fun i ↦ h i))
    rcases hne with ⟨i, hi⟩
    fin_cases i <;>
      · dsimp at hi
        nlinarith [sq_pos_iff.mpr hi, sq_nonneg ((eT.symm u).ofLp 0),
          sq_nonneg ((eT.symm u).ofLp 1), sq_nonneg ((eT.symm u).ofLp 2),
          sq_nonneg ((eT.symm u).ofLp 3)]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    S2.eigenspace_f_decomp_of_posDef_Q x0 B hB_symm hB_pos hQ_symm hQ_pos
  have h6 := S2.finrank_imgDist_eq_two_mul_of_posDef_Q x0 B hB_symm hB_pos hQ_symm hQ_pos
  let P1 := S1.toParacontactMetric (0 : EuclideanSpace ℝ (Fin (2 + 1))) (fun u ↦ by
    obtain ⟨hq0, hq1, hqc⟩ := example5_1_Q_coords 1 1 one_ne_zero 0 u
    refine PiLp.ext fun k ↦ ?_
    change ((S1.Q 0 u : EuclideanSpace ℝ (Fin (2 + 1)))).ofLp k =
      (u : EuclideanSpace ℝ (Fin (2 + 1))).ofLp k
    fin_cases k
    · rw [hq0]; ring
    · rw [hq1]; ring
    · exact hqc 0)
  have hdim1 : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
        (0 : EuclideanSpace ℝ (Fin (2 + 1)))) = 2 * 1 + 1 :=
    finrank_euclideanSpace_fin
  have hpara : P1.etaWedgePhiPow 1 ≠ 0 :=
    TauCeti.ParacontactMetric.etaWedgePhiPow_ne_zero P1 (n := 1) hdim1
  exact ⟨⟨skewPointwiseWitness, hQ_ne,
      compatibleMetricAt_of_totalSkewFrame skewPointwiseWitness b4 hskew⟩,
    ⟨h1, h2, h3, h4, h5, h6⟩,
    S2.isNonDegeneratePlane_xi (by decide) x0,
    hpara,
    S2.volumeForm_ne_zero hdim2,
    S2.orientable hdim2⟩

end Witnesses

end Papers.arxiv_2306_03062
