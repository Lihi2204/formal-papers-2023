module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2309_08901.SurfacePacking

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Surface Variational Potential, Existence and Rigidity on $\Omega$, and Shifted Packing Energy

Establishes the global variational existence and rigidity theory for generalized hyperbolic circle
packings with prescribed total geodesic curvatures and constructs the shifted global Lyapunov
energy $\mathcal{E}(K)$ for Te Ba and Chao Zheng, *Combinatorial curvature flows for generalized
hyperbolic circle packings* (`arXiv:2309.08901v1`), proved under standard Lean axioms.

## Main declarations

* `facePotential`, `facePotential_eq_triPotential`, `surfacePotential`, `surfacePotential_zero`,
  `contDiff_surfacePotential`, `hasFDerivAt_surfacePotential`, `strictConvexOn_surfacePotential`,
  `totalGeodesicCurvature_injective`: surface variational potential $\Phi_T(K)$ with gradient
  $L(K)$, strict convexity on $\mathbb{R}^V$, and global injectivity of `totalGeodesicCurvature`.
* `face_nonempty`, `tendsto_sum_mul_totalGeodesicCurvature_ray`,
  `ray_limit_pos_of_mem_curvaturePolytope`: surface ray asymptotics as $t \to +\infty$ and finite
  layer-cake positivity on the admissible curvature polytope `curvaturePolytope T`.
* `variationalFunctional`, `hasFDerivAt_variationalFunctional`,
  `strictConvexOn_variationalFunctional`, `tendsto_variationalFunctional_cobounded_atTop`,
  `isCompact_sublevel_variationalFunctional`: linear-growth coercivity and compact sublevel sets of
  $\Psi_{\widehat{L}}(K) = \Phi_T(K) - \sum_{i \in V} \widehat{L}_i K_i$ for
  $\widehat{L} \in \Omega$.
* `existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope`,
  `exists_totalGeodesicCurvature_iff_mem_curvaturePolytope`,
  `existsUnique_totalGeodesicCurvature_iff_mem_curvaturePolytope`,
  `exists_genHypCirclePackingMetric_iff_mem_curvaturePolytope`,
  `existsUnique_genHypCirclePackingMetric_of_mem_curvaturePolytope`: existence and uniqueness of
  generalized hyperbolic circle packing metrics realizing prescribed total geodesic curvatures in
  `curvaturePolytope T`.
* `packingEnergy`, `contDiff_packingEnergy`, `packingEnergy_self`, `hasFDerivAt_packingEnergy`,
  `packingEnergy_eq_lineIntegral`, `strictConvexOn_packingEnergy`, `packingEnergy_pos_of_ne`,
  `packingEnergy_nonneg`, `packingEnergy_eq_zero_iff`, `tendsto_packingEnergy_cobounded_atTop`,
  `isCompact_sublevel_packingEnergy`: shifted global packing energy
  $\mathcal{E}(K) = \int_{\widehat{K}}^K \sum_{i \in V} (L_i - \widehat{L}_i)\, dK_i$.

## Source correspondence

Read against `paper_0915.tex`:
* Section 1.2 (lines 192–199): characterization of
  prescribed total geodesic curvatures by $\Omega$ and uniqueness of `(I₁, I₂, k)`.
* Section 3 (lines 471–493): line-integral potential $\mathcal{E}(K)$,
  strict convexity, properness $\lim_{\|K\| \to +\infty} \mathcal{E}(K) = +\infty$, global minimum
  at $\widehat{K}$, and compact sublevel sets.

## Formalization Notes

See `Papers.arxiv_2309_08901.SurfacePacking` regarding the summation index $i \in I$ in the
polytope $\Omega$ (`\label{Eq: key}`, line 196 of `arXiv:2309.08901v1`).
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Real Set
open DiscreteConformal (TriangulatedSurface faceVerts image_faceVerts faceVerts_mem
  faceVerts_equiv_perm sum_faceVerts_attach_eq triVert triVert_apply)
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2309_08901

/-! ### 1. Surface Variational Potential $\Phi_T$ and Injectivity of `totalGeodesicCurvature` -/

section SurfacePotential

private def triVertCLM {V : Type*} (g : Fin 3 ↪ V) : (V → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (g a)

private lemma triVertCLM_apply {V : Type*} (g : Fin 3 ↪ V) (K : V → ℝ) :
    triVertCLM g K = triVert g K := rfl

/-- Single-face variational potential $\Phi_f(K)$ on a 3-element face `f` in log-curvature
coordinates $K : V \to \mathbb{R}$. -/
noncomputable def facePotential {V : Type*} (K : V → ℝ) (f : Finset V)
    (hf : f.card = 3) : ℝ :=
  triPotential (triVert (faceVerts f hf) K)

/-- Definitional unfolding of `facePotential`. -/
lemma facePotential_def {V : Type*} (K : V → ℝ) (f : Finset V) (hf : f.card = 3) :
    facePotential K f hf = triPotential (triVert (faceVerts f hf) K) := rfl

/-- Agreement of `facePotential` with `triPotential` under any embedding `g : Fin 3 ↪ V` whose
image is `f`. -/
theorem facePotential_eq_triPotential {V : Type*} [DecidableEq V] (K : V → ℝ) {f : Finset V}
    (hf : f.card = 3) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    facePotential K f hf = triPotential (triVert g K) := by
  let g₀ := faceVerts f hf
  obtain ⟨σ, hσ⟩ := faceVerts_equiv_perm g₀ g (image_faceVerts f hf) hg
  have hcomp : triVert g K = triVert g₀ K ∘ σ := by ext a; simp [triVert_apply, hσ a]
  rw [facePotential_def, hcomp, triPotential_perm]

private lemma contDiff_facePotential {V : Type*} [Fintype V] {f : Finset V}
    (hf : f.card = 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K : V → ℝ ↦ facePotential K f hf) :=
  contDiff_triPotential.comp (triVertCLM (faceVerts f hf)).contDiff

private lemma hasFDerivAt_facePotential {V : Type*} [Fintype V] [DecidableEq V] (K : V → ℝ)
    {f : Finset V} (hf : f.card = 3) :
    HasFDerivAt (fun K' : V → ℝ ↦ facePotential K' f hf)
      (∑ i : V, (if hi : i ∈ f then faceGeodCurv K f hf i hi else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) K := by
  let g := faceVerts f hf
  have hg := image_faceVerts f hf
  have hcomp := (hasFDerivAt_triPotential (triVert g K)).comp K (triVertCLM g).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, triVertCLM_apply, triVert_apply]
  have h1 : (∑ a : Fin 3, triGeodCurv (triVert g K) a * v (g a)) =
      ∑ a : Fin 3, faceGeodCurv K f hf (g a) (faceVerts_mem f hf a) * v (g a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [faceGeodCurv_eq_triGeodCurv K hf g hg a (faceVerts_mem f hf a)]
  rw [h1, sum_faceVerts_attach_eq f hf (fun i hi ↦ faceGeodCurv K f hf i hi * v i)]
  let fn : V → ℝ := fun i ↦ (if hi : i ∈ f then faceGeodCurv K f hf i hi else 0) * v i
  calc (∑ u ∈ f.attach, faceGeodCurv K f hf u.1 u.2 * v u.1)
      = ∑ u ∈ f.attach, fn u.1 :=
        Finset.sum_congr rfl fun u _ ↦ by dsimp [fn]; rw [dite_eq_left u.2]
    _ = ∑ i ∈ f, fn i := Finset.sum_attach f fn
    _ = ∑ i : V, fn i := Finset.sum_subset (Finset.subset_univ f) fun i _ hif ↦ by
          dsimp [fn]; rw [dite_eq_right hif, zero_mul]

/-- Surface variational potential $\Phi_T(K) = \sum_{f \in F} \Phi_f(K)$ on a closed connected
triangulated surface `T`. -/
noncomputable def surfacePotential {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K : V → ℝ) : ℝ :=
  ∑ f ∈ T.faces.attach, facePotential K f.1 (T.face_card f.1 f.2)

/-- Definitional unfolding of `surfacePotential`. -/
lemma surfacePotential_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K : V → ℝ) :
    surfacePotential T K = ∑ f ∈ T.faces.attach, facePotential K f.1 (T.face_card f.1 f.2) := rfl

/-- Normalization `surfacePotential T 0 = 0` at the horocycle origin $K = 0$. -/
@[simp, grind =]
theorem surfacePotential_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) :
    surfacePotential T 0 = 0 := by
  rw [surfacePotential_def]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have h0 : triVert (faceVerts f.1 (T.face_card f.1 f.2)) (0 : V → ℝ) = 0 := by ext a; rfl
  rw [facePotential_def, h0, triPotential_zero]

/-- Smoothness ($C^\infty$) of `surfacePotential T` on `V → ℝ`. -/
theorem contDiff_surfacePotential {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) :
    ContDiff ℝ (⊤ : ℕ∞) (surfacePotential T) :=
  ContDiff.sum fun f _ ↦ contDiff_facePotential (T.face_card f.1 f.2)

/-- Exact gradient formula $\nabla \Phi_T(K) = L(K)$: the Fréchet derivative of
`surfacePotential T` at `K` is $\sum_{i \in V} L_i(K)\, \mathrm{proj}_i$. -/
theorem hasFDerivAt_surfacePotential {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K : V → ℝ) :
    HasFDerivAt (surfacePotential T)
      (∑ i : V, totalGeodesicCurvature T K i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) K := by
  have hsum := HasFDerivAt.sum (u := T.faces.attach)
    (A := fun f (K' : V → ℝ) ↦ facePotential K' f.1 (T.face_card f.1 f.2))
    (A' := fun f ↦ ∑ i : V, (if hi : i ∈ f.1 then
      faceGeodCurv K f.1 (T.face_card f.1 f.2) i hi else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)
    fun f _ ↦ hasFDerivAt_facePotential K (T.face_card f.1 f.2)
  have hfn : (∑ f ∈ T.faces.attach, fun K' : V → ℝ ↦ facePotential K' f.1 (T.face_card f.1 f.2)) =
      surfacePotential T := by ext K'; simp [surfacePotential_def]
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    totalGeodesicCurvature_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma hasDerivAt_sum_mul_totalGeodesicCurvature_line {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (x d : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : V, d i * totalGeodesicCurvature T (x + s • d) i)
      (d ⬝ᵥ (curvatureJacobian T (x + t • d) *ᵥ d)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hterm : ∀ i : V,
      HasDerivAt (fun s : ℝ ↦ d i * totalGeodesicCurvature T (x + s • d) i)
        (d i * (curvatureJacobian T (x + t • d) *ᵥ d) i) t := fun i ↦ by
    have hLi := (hasFDerivAt_totalGeodesicCurvature T (x + t • d) i).comp_hasDerivAt t hline
    refine (hLi.const_mul (d i)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset V)) fun i _ ↦ hterm i
  have hfn : (∑ i : V, fun s : ℝ ↦ d i * totalGeodesicCurvature T (x + s • d) i) =
      fun s : ℝ ↦ ∑ i : V, d i * totalGeodesicCurvature T (x + s • d) i := by ext s; simp
  rwa [hfn] at hsum

private lemma strictMono_sum_mul_totalGeodesicCurvature_line {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (x : V → ℝ) {d : V → ℝ} (hd : d ≠ 0) :
    StrictMono (fun s : ℝ ↦ ∑ i : V, d i * totalGeodesicCurvature T (x + s • d) i) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_sum_mul_totalGeodesicCurvature_line T x d t).deriv]
  simpa using (posDef_curvatureJacobian T (x + t • d)).dotProduct_mulVec_pos hd

/-- Strict convexity of `surfacePotential T` on `Set.univ : Set (V → ℝ)`. -/
theorem strictConvexOn_surfacePotential {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) :
    StrictConvexOn ℝ Set.univ (surfacePotential T) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let d : V → ℝ := y - x
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let φ : ℝ → ℝ := fun t ↦ surfacePotential T (x + t • d)
  let φ' : ℝ → ℝ := fun t ↦ ∑ i : V, d i * totalGeodesicCurvature T (x + t • d) i
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    refine ((hasFDerivAt_surfacePotential T (x + t • d)).comp_hasDerivAt t hline).congr_deriv ?_
    simp [φ', ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hderiv_eq : deriv φ = φ' := funext fun t ↦ (hφ_deriv t).deriv
  have hφ'_mono : StrictMono (deriv φ) := by
    rw [hderiv_eq]; exact strictMono_sum_mul_totalGeodesicCurvature_line T x hd_ne
  have hφ_cont : Continuous φ :=
    (contDiff_surfacePotential T).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hineq := (hφ'_mono.strictConvexOn_univ_of_deriv hφ_cont).2
    trivial trivial zero_ne_one ha hb hab
  have hcomb : x + (a • (0 : ℝ) + b • (1 : ℝ)) • d = a • x + b • y := by
    ext i
    simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero, zero_add,
      mul_one]
    linear_combination -x i * hab
  have h0 : φ 0 = surfacePotential T x := by simp [φ]
  have h1 : φ 1 = surfacePotential T y := by simp [φ, d]
  change φ (a • (0 : ℝ) + b • (1 : ℝ)) < a • φ 0 + b • φ 1 at hineq
  simpa only [φ, hcomb, h0, h1] using hineq

/-- Global injectivity (rigidity) of `totalGeodesicCurvature T : (V → ℝ) → (V → ℝ)`. -/
theorem totalGeodesicCurvature_injective {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) :
    Function.Injective (totalGeodesicCurvature T) := by
  intro K₁ K₂ hEq
  by_contra hne
  have hd : K₂ - K₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hlt := strictMono_sum_mul_totalGeodesicCurvature_line T K₁ hd zero_lt_one
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hEq] at hlt
  exact lt_irrefl _ hlt

end SurfacePotential

/-! ### 2. Surface Ray Asymptotics and Finite Layer-Cake Positivity on $\Omega$ -/

section RayAsymptotics

private lemma tendsto_sum_finset {α β : Type*} {l : Filter β} (s : Finset α) {f : α → β → ℝ}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a₀ s' ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    exact (hf a₀ (Finset.mem_insert_self a₀ s')).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a₀ s' ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    exact (hf a₀ (Finset.mem_insert_self a₀ s')).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

/-- Every triangular face of `T` is nonempty (`f.card = 3`). -/
theorem face_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {f : Finset V} (hf : f ∈ T.faces) :
    f.Nonempty :=
  Finset.card_pos.mp (by rw [T.face_card f hf]; decide)

/-- Surface ray asymptotics: for any direction `v : V → ℝ`,
$\lim_{t \to +\infty} \sum_{i \in V} v_i\, L_i(t v) = \pi \sum_{f \in F} \max_{i \in f}
\max(v_i, 0)$. -/
theorem tendsto_sum_mul_totalGeodesicCurvature_ray {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → ℝ) :
    Tendsto (fun t : ℝ ↦ ∑ i : V, v i * totalGeodesicCurvature T (t • v) i) atTop
      (𝓝 (Real.pi * ∑ f ∈ T.faces.attach,
        f.1.sup' (face_nonempty T f.2) (fun i ↦ max (v i) 0))) := by
  have h_eq : (fun t : ℝ ↦ ∑ i : V, v i * totalGeodesicCurvature T (t • v) i) =
      fun t : ℝ ↦ ∑ f ∈ T.faces.attach,
        ∑ a : Fin 3, (triVert (faceVerts f.1 (T.face_card f.1 f.2)) v) a *
          triGeodCurv (t • triVert (faceVerts f.1 (T.face_card f.1 f.2)) v) a := by
    ext t
    simp only [totalGeodesicCurvature_apply, Finset.mul_sum, mul_dite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    let hf3 := T.face_card f.1 f.2
    let g := faceVerts f.1 hf3
    have hg := image_faceVerts f.1 hf3
    let fn : V → ℝ := fun i ↦ if hi : i ∈ f.1 then v i * faceGeodCurv (t • v) f.1 hf3 i hi else 0
    have h1 : (∑ i : V, (if hi : i ∈ f.1 then v i * faceGeodCurv (t • v) f.1 hf3 i hi else 0)) =
        ∑ u ∈ f.1.attach, v u.1 * faceGeodCurv (t • v) f.1 hf3 u.1 u.2 := by
      calc (∑ i : V, fn i)
          = ∑ i ∈ f.1, fn i := (Finset.sum_subset (Finset.subset_univ f.1)
              fun i _ hif ↦ dite_eq_right hif).symm
        _ = ∑ u ∈ f.1.attach, fn u.1 := (Finset.sum_attach f.1 fn).symm
        _ = ∑ u ∈ f.1.attach, v u.1 * faceGeodCurv (t • v) f.1 hf3 u.1 u.2 :=
              Finset.sum_congr rfl fun u _ ↦ dite_eq_left u.2
    rw [h1, ← sum_faceVerts_attach_eq f.1 hf3
      (fun i hi ↦ v i * faceGeodCurv (t • v) f.1 hf3 i hi)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [faceGeodCurv_eq_triGeodCurv (t • v) hf3 g hg a (faceVerts_mem f.1 hf3 a)]
    rfl
  rw [h_eq, Finset.mul_sum]
  refine tendsto_sum_finset T.faces.attach fun f _ ↦ ?_
  let hf3 := T.face_card f.1 f.2
  let g := faceVerts f.1 hf3
  have hg := image_faceVerts f.1 hf3
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun a : Fin 3 ↦ max ((triVert g v) a) 0) =
      f.1.sup' (face_nonempty T f.2) (fun i ↦ max (v i) 0) := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ ↦
        Finset.le_sup' (fun i ↦ max (v i) 0) (faceVerts_mem f.1 hf3 a)
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hg.symm ▸ hi)
      exact Finset.le_sup' (fun b : Fin 3 ↦ max ((triVert g v) b) 0) (Finset.mem_univ a)
  rw [← hsup]
  exact tendsto_sum_mul_triGeodCurv_ray (triVert g v)

private noncomputable def faceSupSum {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (w : V → ℝ) : ℝ :=
  ∑ f ∈ T.faces.attach, f.1.sup' (face_nonempty T f.2) w

private lemma layer_cake_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) :
    ∀ (n : ℕ) (w : V → ℝ),
      (Finset.univ.filter (fun i : V ↦ 0 < w i)).card = n →
      (∀ i : V, 0 ≤ w i) →
      (0 ≤ Real.pi * faceSupSum T w - ∑ i : V, w i * Lhat i) ∧
        (0 < n → 0 < Real.pi * faceSupSum T w - ∑ i : V, w i * Lhat i) := by
  intro n
  refine Nat.strong_induction_on n fun n ih w hcard hw ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hw0 : ∀ i : V, w i = 0 := fun i ↦ by
      have hnot : i ∉ Finset.univ.filter (fun j : V ↦ 0 < w j) := by
        rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
      have hle : ¬ (0 < w i) := fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      linarith [hw i]
    have hsup0 : faceSupSum T w = 0 := by
      dsimp [faceSupSum]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hfn : w = fun _ ↦ 0 := funext hw0
      rw [hfn, Finset.sup'_const]
    have hsum0 : (∑ i : V, w i * Lhat i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hw0 i, zero_mul]
    rw [hsup0, hsum0, mul_zero, sub_zero]
    exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
  · let I : Finset V := Finset.univ.filter (fun i : V ↦ 0 < w i)
    have hI_card : I.card = n := hcard
    have hI : I.Nonempty := Finset.card_pos.mp (hI_card ▸ hn_pos)
    let m : ℝ := I.inf' hI w
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hI).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    obtain ⟨i₀, hi₀I, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hI w
    let w' : V → ℝ := fun i ↦ if i ∈ I then w i - m else 0
    have hw'_nn : ∀ i : V, 0 ≤ w' i := fun i ↦ by
      dsimp [w']
      split_ifs with hi
      · linarith [Finset.inf'_le w hi]
      · exact le_rfl
    have hw_decomp : ∀ i : V, w i = w' i + if i ∈ I then m else 0 := fun i ↦ by
      dsimp [w']
      split_ifs with hi
      · ring
      · have hle : ¬ (0 < w i) := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        linarith [hw i]
    let I' : Finset V := Finset.univ.filter (fun i : V ↦ 0 < w' i)
    have hI'_lt : I'.card < n := by
      rw [← hI_card]
      refine Finset.card_lt_card ⟨fun i hi' ↦ ?_, fun hsub ↦ ?_⟩
      · have hp : 0 < w' i := (Finset.mem_filter.mp hi').2
        by_contra hni
        simp [w', hni] at hp
      · have hi₀' : i₀ ∈ I' := hsub hi₀I
        have hp : 0 < w' i₀ := (Finset.mem_filter.mp hi₀').2
        dsimp [w'] at hp
        rw [ite_eq_left hi₀I, ← hi₀_eq, sub_self] at hp
        exact lt_irrefl 0 hp
    have hlin_eq : (∑ i : V, w i * Lhat i) =
        (∑ i : V, w' i * Lhat i) + m * ∑ i ∈ I, Lhat i := by
      have h1 : (∑ i : V, w i * Lhat i) =
          ∑ i : V, (w' i * Lhat i + if i ∈ I then m * Lhat i else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hw_decomp i]; split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.mul_sum]
    have hface_sup : ∀ f ∈ T.faces.attach,
        f.1.sup' (face_nonempty T f.2) w =
          f.1.sup' (face_nonempty T f.2) w' + if (f.1 ∩ I).Nonempty then m else 0 := by
      intro f _
      let hne := face_nonempty T f.2
      by_cases h_int : (f.1 ∩ I).Nonempty
      · rw [ite_eq_left h_int]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hif ↦ ?_
          rw [hw_decomp i]
          have h1 : w' i ≤ f.1.sup' hne w' := Finset.le_sup' w' hif
          have h2 : (if i ∈ I then m else 0) ≤ m := by split_ifs <;> linarith
          linarith
        · obtain ⟨u, hu⟩ := h_int
          rcases Finset.mem_inter.mp hu with ⟨huf, huI⟩
          have hm_le_sup : m ≤ f.1.sup' hne w :=
            (Finset.inf'_le w huI).trans (Finset.le_sup' w huf)
          have hle_sub : f.1.sup' hne w' ≤ f.1.sup' hne w - m := by
            refine Finset.sup'_le _ _ fun j hjf ↦ ?_
            dsimp [w']
            split_ifs with hjI
            · linarith [Finset.le_sup' w hjf]
            · linarith
          linarith
      · rw [ite_eq_right h_int, add_zero]
        refine Finset.sup'_congr hne rfl fun j hjf ↦ ?_
        have hjI : j ∉ I := fun hjI ↦ h_int ⟨j, Finset.mem_inter.mpr ⟨hjf, hjI⟩⟩
        rw [hw_decomp j, ite_eq_right hjI, add_zero]
    have hsup_eq : faceSupSum T w = faceSupSum T w' + m * (facesMeeting T I).card := by
      dsimp [faceSupSum]
      rw [Finset.sum_congr rfl hface_sup, Finset.sum_add_distrib]
      congr 1
      have hcard_fm : ((facesMeeting T I).card : ℝ) =
          ∑ f ∈ T.faces.attach, if (f.1 ∩ I).Nonempty then (1 : ℝ) else 0 := by
        rw [facesMeeting_def, Finset.card_filter, Nat.cast_sum,
          ← Finset.sum_attach T.faces (fun f ↦ ((if (f ∩ I).Nonempty then 1 else 0 : ℕ) : ℝ))]
        exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
      rw [hcard_fm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> ring
    have h_ih := (ih I'.card hI'_lt w' rfl hw'_nn).1
    have h_poly : 0 < Real.pi * (facesMeeting T I).card - ∑ i ∈ I, Lhat i :=
      sub_pos.mpr (hL.2 I hI)
    have h_pos : 0 < Real.pi * faceSupSum T w - ∑ i : V, w i * Lhat i := by
      rw [hsup_eq, hlin_eq]
      have hsplit : Real.pi * (faceSupSum T w' + m * (facesMeeting T I).card) -
          ((∑ i : V, w' i * Lhat i) + m * ∑ i ∈ I, Lhat i) =
          (Real.pi * faceSupSum T w' - ∑ i : V, w' i * Lhat i) +
            m * (Real.pi * (facesMeeting T I).card - ∑ i ∈ I, Lhat i) := by ring
      rw [hsplit]
      exact add_pos_of_nonneg_of_pos h_ih (mul_pos hm_pos h_poly)
    exact ⟨h_pos.le, fun _ ↦ h_pos⟩

/-- Finite layer-cake positivity on `curvaturePolytope T`: for every $\widehat{L} \in \Omega$ and
every nonzero direction $v \in \mathbb{R}^V \setminus \{0\}$,
$0 < \pi \sum_{f \in F} \max_{i \in f} \max(v_i, 0) - \sum_{i \in V} v_i \widehat{L}_i$. -/
theorem ray_limit_pos_of_mem_curvaturePolytope {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T)
    {v : V → ℝ} (hv : v ≠ 0) :
    0 < Real.pi * (∑ f ∈ T.faces.attach,
        f.1.sup' (face_nonempty T f.2) (fun i ↦ max (v i) 0)) -
      ∑ i : V, v i * Lhat i := by
  let w : V → ℝ := fun i ↦ max (v i) 0
  have hw_nn : ∀ i : V, 0 ≤ w i := fun i ↦ le_max_right _ _
  have hv_decomp : ∀ i : V, v i = w i - max (-v i) 0 := fun i ↦ by
    dsimp [w]
    rcases le_or_gt 0 (v i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]
  have hrew : Real.pi * faceSupSum T w - ∑ i : V, v i * Lhat i =
      (Real.pi * faceSupSum T w - ∑ i : V, w i * Lhat i) +
        ∑ i : V, max (-v i) 0 * Lhat i := by
    have hsum : (∑ i : V, v i * Lhat i) =
        (∑ i : V, w i * Lhat i) - ∑ i : V, max (-v i) 0 * Lhat i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hv_decomp i, sub_mul]
    linarith
  change 0 < Real.pi * faceSupSum T w - ∑ i : V, v i * Lhat i
  rw [hrew]
  have hneg_nn : 0 ≤ ∑ i : V, max (-v i) 0 * Lhat i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hL.1 i).le
  have h_lc := layer_cake_nonneg hL (Finset.univ.filter (fun i : V ↦ 0 < w i)).card w rfl hw_nn
  by_cases hw0 : w = 0
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hwi₀ : max (v i₀) 0 = 0 := congrFun hw0 i₀
    have hvi₀_neg : v i₀ < 0 := lt_of_le_of_ne (max_eq_right_iff.mp hwi₀) hi₀
    have hterm_pos : 0 < ∑ i : V, max (-v i) 0 * Lhat i := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_max_right _ _) (hL.1 i).le)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      rw [max_eq_left (neg_pos.mpr hvi₀_neg).le]
      exact mul_pos (neg_pos.mpr hvi₀_neg) (hL.1 i₀)
    exact add_pos_of_nonneg_of_pos h_lc.1 hterm_pos
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
    have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) (Ne.symm hi₀)
    have hcard_pos : 0 < (Finset.univ.filter (fun i : V ↦ 0 < w i)).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩⟩
    exact add_pos_of_pos_of_nonneg (h_lc.2 hcard_pos) hneg_nn

end RayAsymptotics

/-! ### 3. Coercivity and Existence/Rigidity of Packings with Prescribed Curvatures -/

section ExistenceAndRigidity

/-- Shifted variational functional $\Psi_{\widehat{L}}(K) = \Phi_T(K) - \sum_{i \in V}
\widehat{L}_i K_i$, whose critical points satisfy $L(K) = \widehat{L}$. -/
noncomputable def variationalFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) : ℝ :=
  surfacePotential T K - ∑ i : V, Lhat i * K i

/-- Definitional unfolding of `variationalFunctional`. -/
lemma variationalFunctional_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    variationalFunctional T Lhat K = surfacePotential T K - ∑ i : V, Lhat i * K i := rfl

/-- Normalization `variationalFunctional T Lhat 0 = 0`. -/
@[simp, grind =]
theorem variationalFunctional_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    variationalFunctional T Lhat 0 = 0 := by
  simp [variationalFunctional_def]

/-- Smoothness ($C^\infty$) of `variationalFunctional T Lhat` on `V → ℝ`. -/
theorem contDiff_variationalFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (variationalFunctional T Lhat) := by
  refine (contDiff_surfacePotential T).sub (ContDiff.sum fun i _ ↦ ?_)
  exact contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).contDiff

/-- Fréchet derivative of `variationalFunctional T Lhat`:
$\nabla \Psi_{\widehat{L}}(K) = L(K) - \widehat{L}$. -/
theorem hasFDerivAt_variationalFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    HasFDerivAt (variationalFunctional T Lhat)
      (∑ i : V, (totalGeodesicCurvature T K i - Lhat i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) K := by
  let lin : (V → ℝ) →L[ℝ] ℝ :=
    ∑ i : V, Lhat i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hsub := (hasFDerivAt_surfacePotential T K).sub lin.hasFDerivAt
  have hfn : surfacePotential T - ⇑lin = variationalFunctional T Lhat := by
    ext K'; simp [variationalFunctional_def, lin, smul_eq_mul]
  rw [hfn] at hsub
  refine hsub.congr_fderiv ?_
  ext v
  simp [lin, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]

/-- Strict convexity of `variationalFunctional T Lhat` on `Set.univ : Set (V → ℝ)`. -/
theorem strictConvexOn_variationalFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    StrictConvexOn ℝ Set.univ (variationalFunctional T Lhat) := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsp := (strictConvexOn_surfacePotential T).2 hx hy hxy ha hb hab
  simp only [variationalFunctional_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hsp ⊢
  have hlin : (∑ i : V, Lhat i * (a * x i + b * y i)) =
      a * (∑ i : V, Lhat i * x i) + b * (∑ i : V, Lhat i * y i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma monotone_ray_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat v : V → ℝ) :
    Monotone (fun t : ℝ ↦ ∑ i : V, v i * (totalGeodesicCurvature T (t • v) i - Lhat i)) := by
  by_cases hv : v = 0
  · subst hv; simpa using monotone_const
  · intro t₁ t₂ ht
    have hsm := (strictMono_sum_mul_totalGeodesicCurvature_line T 0 hv).monotone ht
    simp only [zero_add, mul_sub, Finset.sum_sub_distrib] at hsm ⊢
    linarith

private lemma exists_linear_lower_bound_variationalFunctional
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) :
    ∃ (T₀ δ B : ℝ), 0 < T₀ ∧ 0 < δ ∧
      ∀ K : V → ℝ, T₀ ≤ ‖K‖ → δ * ‖K‖ + B ≤ variationalFunctional T Lhat K := by
  let g : (V → ℝ) → ℝ → ℝ := fun v t ↦
    ∑ i : V, v i * (totalGeodesicCurvature T (t • v) i - Lhat i)
  have hg_cont : ∀ t : ℝ, Continuous (fun v : V → ℝ ↦ g v t) := fun t ↦ by
    refine continuous_sum_finset Finset.univ fun i _ ↦ (continuous_apply i).mul ?_
    exact (((contDiff_totalGeodesicCurvature_apply T i).continuous.comp
      (continuous_id.const_smul t)).sub continuous_const)
  let S : Set (V → ℝ) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  obtain ⟨v₀⟩ := T.nonempty
  have hS_ne : S.Nonempty := by
    let e₀ : V → ℝ := Pi.single v₀ 1
    refine ⟨e₀, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      by_cases hi : i = v₀ <;> simp [e₀, hi]
    · have h1 : (1 : ℝ) = ‖e₀ v₀‖ := by simp [e₀]
      rw [h1]
      exact norm_le_pi_norm e₀ v₀
  let U : ℕ → Set (V → ℝ) := fun N ↦ {v : V → ℝ | 0 < g v ((N + 1 : ℕ) : ℝ)}
  have hU_open : ∀ N : ℕ, IsOpen (U N) := fun N ↦ isOpen_lt continuous_const (hg_cont _)
  have hU_cov : S ⊆ ⋃ N : ℕ, U N := by
    intro v hv
    have hv_ne : v ≠ 0 := by
      intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv; exact zero_ne_one hv
    have hlim : Tendsto (g v) atTop
        (𝓝 (Real.pi * (∑ f ∈ T.faces.attach,
            f.1.sup' (face_nonempty T f.2) (fun i ↦ max (v i) 0)) -
          ∑ i : V, v i * Lhat i)) := by
      have heq : g v = fun t : ℝ ↦
          (∑ i : V, v i * totalGeodesicCurvature T (t • v) i) - ∑ i : V, v i * Lhat i := by
        ext t; simp [g, mul_sub, Finset.sum_sub_distrib]
      rw [heq]
      exact (tendsto_sum_mul_totalGeodesicCurvature_ray T v).sub tendsto_const_nhds
    have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hev := (hlim.comp hnat).eventually
      (lt_mem_nhds (ray_limit_pos_of_mem_curvaturePolytope hL hv_ne))
    obtain ⟨N, hN⟩ := hev.exists
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  obtain ⟨finCov, hfinCov⟩ := hS_compact.elim_finite_subcover U hU_open hU_cov
  let N₀ : ℕ := finCov.sup id
  let T₀ : ℝ := ((N₀ + 1 : ℕ) : ℝ)
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hg_pos_on_S : ∀ v ∈ S, 0 < g v T₀ := fun v hv ↦ by
    obtain ⟨N, hN_mem, hvU⟩ := Set.mem_iUnion₂.mp (hfinCov hv)
    have hle_nat : N + 1 ≤ N₀ + 1 := Nat.add_le_add_right (Finset.le_sup (f := id) hN_mem) 1
    have hle_real : ((N + 1 : ℕ) : ℝ) ≤ T₀ := by dsimp [T₀]; exact_mod_cast hle_nat
    exact lt_of_lt_of_le hvU (monotone_ray_deriv T Lhat v hle_real)
  obtain ⟨v_min, hv_min_S, hv_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (hg_cont T₀).continuousOn
  let δ : ℝ := g v_min T₀
  have hδ_pos : 0 < δ := hg_pos_on_S v_min hv_min_S
  have hV_cont : Continuous (fun v : V → ℝ ↦ variationalFunctional T Lhat (T₀ • v)) :=
    (contDiff_variationalFunctional T Lhat).continuous.comp (continuous_id.const_smul T₀)
  obtain ⟨v_base, _, hv_base⟩ := hS_compact.exists_isMinOn hS_ne hV_cont.continuousOn
  let C₀ : ℝ := variationalFunctional T Lhat (T₀ • v_base)
  refine ⟨T₀, δ, C₀ - δ * T₀, hT₀_pos, hδ_pos, fun K hK ↦ ?_⟩
  let r : ℝ := ‖K‖
  have hr_pos : 0 < r := lt_of_lt_of_le hT₀_pos hK
  let v : V → ℝ := r⁻¹ • K
  have hv_S : v ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_cancel₀ hr_pos.ne']
  have hrv : r • v = K := smul_inv_smul₀ hr_pos.ne' K
  let ψ : ℝ → ℝ := fun t ↦ variationalFunctional T Lhat (t • v)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (g v t) t := fun t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    refine ((hasFDerivAt_variationalFunctional T Lhat (t • v)).comp_hasDerivAt t hray).congr_deriv
      ?_
    simp [g, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hg_v_cont : Continuous (g v) := by
    refine continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (((contDiff_totalGeodesicCurvature_apply T i).continuous.comp
      (continuous_id.smul continuous_const)).sub continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hψ_deriv t) (hg_v_cont.intervalIntegrable T₀ r)
  have hmono_int : ∫ _ in T₀..r, δ ≤ ∫ t in T₀..r, g v t := by
    refine intervalIntegral.integral_mono_on hK intervalIntegrable_const
      (hg_v_cont.intervalIntegrable T₀ r) fun t ht ↦ ?_
    exact (hv_min hv_S).trans (monotone_ray_deriv T Lhat v ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, hFTC] at hmono_int
  have hC₀_le : C₀ ≤ ψ T₀ := hv_base hv_S
  have hψr : ψ r = variationalFunctional T Lhat K := by dsimp [ψ]; rw [hrv]
  linarith

/-- Coercivity (`variationalFunctional T Lhat K → +∞` as `‖K‖ → +∞`) whenever
`Lhat ∈ curvaturePolytope T`. -/
theorem tendsto_variationalFunctional_cobounded_atTop {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) :
    Tendsto (variationalFunctional T Lhat) (Bornology.cobounded (V → ℝ)) atTop := by
  obtain ⟨T₀, δ, B, _, hδ, hbd⟩ := exists_linear_lower_bound_variationalFunctional hL
  have hnorm : Tendsto (fun K : V → ℝ ↦ ‖K‖) (Bornology.cobounded (V → ℝ)) atTop :=
    tendsto_norm_cobounded_atTop
  have hlin : Tendsto (fun K : V → ℝ ↦ δ * ‖K‖ + B) (Bornology.cobounded (V → ℝ)) atTop :=
    (hnorm.const_mul_atTop hδ).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (Bornology.cobounded (V → ℝ)) ?_ hlin
  filter_upwards [hnorm.eventually_ge_atTop T₀] with K hK using hbd K hK

/-- Compactness of every sublevel set `{K | variationalFunctional T Lhat K ≤ c}` when
`Lhat ∈ curvaturePolytope T`. -/
theorem isCompact_sublevel_variationalFunctional {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) (c : ℝ) :
    IsCompact {K : V → ℝ | variationalFunctional T Lhat K ≤ c} := by
  have hclosed : IsClosed {K : V → ℝ | variationalFunctional T Lhat K ≤ c} :=
    isClosed_le (contDiff_variationalFunctional T Lhat).continuous continuous_const
  obtain ⟨T₀, δ, B, _, hδ, hbd⟩ := exists_linear_lower_bound_variationalFunctional hL
  have hbdd : Bornology.IsBounded {K : V → ℝ | variationalFunctional T Lhat K ≤ c} := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max T₀ ((c - B) / δ), fun K (hK : variationalFunctional T Lhat K ≤ c) ↦ ?_⟩
    rcases lt_or_ge ‖K‖ T₀ with hlt | hge
    · exact hlt.le.trans (le_max_left _ _)
    · have hle : ‖K‖ * δ ≤ c - B := by linarith [hbd K hge]
      exact ((le_div_iff₀ hδ).mpr hle).trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- For every $\widehat{L} \in \Omega$, there exists a unique log-curvature vector
$\widehat{K} : V \to \mathbb{R}$ such that `totalGeodesicCurvature T Khat = Lhat`. -/
theorem existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ}
    (hL : Lhat ∈ curvaturePolytope T) :
    ∃! K : V → ℝ, totalGeodesicCurvature T K = Lhat := by
  let S₀ : Set (V → ℝ) := {K : V → ℝ | variationalFunctional T Lhat K ≤ 0}
  have hS₀_compact : IsCompact S₀ := isCompact_sublevel_variationalFunctional hL 0
  have hS₀_ne : S₀.Nonempty := ⟨0, by simp [S₀]⟩
  obtain ⟨Khat, hKhat_mem, hKhat_min⟩ :=
    hS₀_compact.exists_isMinOn hS₀_ne
      (contDiff_variationalFunctional T Lhat).continuous.continuousOn
  have hglob : IsMinOn (variationalFunctional T Lhat) Set.univ Khat := fun K _ ↦ by
    change variationalFunctional T Lhat Khat ≤ variationalFunctional T Lhat K
    by_cases hK : variationalFunctional T Lhat K ≤ 0
    · exact hKhat_min hK
    · have hle0 : variationalFunctional T Lhat Khat ≤ 0 := hKhat_mem
      linarith
  have hloc : IsLocalMin (variationalFunctional T Lhat) Khat := hglob.isLocalMin Filter.univ_mem
  have hfderiv0 : fderiv ℝ (variationalFunctional T Lhat) Khat = 0 := hloc.fderiv_eq_zero
  rw [(hasFDerivAt_variationalFunctional T Lhat Khat).fderiv] at hfderiv0
  have hEq : totalGeodesicCurvature T Khat = Lhat := by
    ext i
    have hi := congrArg (fun L : (V → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hfderiv0
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hi
    linarith
  exact ⟨Khat, hEq, fun K' hK' ↦ totalGeodesicCurvature_injective T (hK'.trans hEq.symm)⟩

/-- Characterization of realizable total geodesic curvatures in log-coordinates:
`(∃ K, totalGeodesicCurvature T K = Lhat) ↔ Lhat ∈ curvaturePolytope T`. -/
theorem exists_totalGeodesicCurvature_iff_mem_curvaturePolytope
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ} :
    (∃ K : V → ℝ, totalGeodesicCurvature T K = Lhat) ↔ Lhat ∈ curvaturePolytope T :=
  ⟨fun ⟨K, hK⟩ ↦ hK ▸ totalGeodesicCurvature_mem_curvaturePolytope T K,
    fun hL ↦ (existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL).exists⟩

/-- Unique-existence characterization of realizable total geodesic curvatures in log-coordinates:
`(∃! K, totalGeodesicCurvature T K = Lhat) ↔ Lhat ∈ curvaturePolytope T`. -/
theorem existsUnique_totalGeodesicCurvature_iff_mem_curvaturePolytope
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ} :
    (∃! K : V → ℝ, totalGeodesicCurvature T K = Lhat) ↔ Lhat ∈ curvaturePolytope T :=
  ⟨fun h ↦ exists_totalGeodesicCurvature_iff_mem_curvaturePolytope.mp h.exists,
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope⟩

/-- Existence and rigidity of generalized hyperbolic circle packing metrics `(I₁, I₂, k)` for any
prescribed total geodesic curvature vector `Lhat ∈ curvaturePolytope T`. -/
theorem existsUnique_genHypCirclePackingMetric_of_mem_curvaturePolytope
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ}
    (hL : Lhat ∈ curvaturePolytope T) :
    ∃ (I₁ I₂ : Finset V) (k : V → ℝ),
      (IsGenHypCirclePackingMetric I₁ I₂ k ∧ totalGeodesicCurvatureOfCurv T k = Lhat) ∧
      ∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
        IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
        I₁' = I₁ ∧ I₂' = I₂ ∧ k' = k := by
  obtain ⟨K, hK_eq, hK_uniq⟩ := existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  let k : V → ℝ := fun i ↦ Real.exp (K i)
  have hk_pos : ∀ i : V, 0 < k i := fun i ↦ Real.exp_pos (K i)
  have hk_metric : IsGenHypCirclePackingMetric (hypercycleVerts k) (horocycleVerts k) k :=
    isGenHypCirclePackingMetric_canonical hk_pos
  refine ⟨hypercycleVerts k, horocycleVerts k, k, ⟨hk_metric, hK_eq⟩,
    fun I₁' I₂' k' ⟨hk'_metric, hk'_eq⟩ ↦ ?_⟩
  let K' : V → ℝ := fun i ↦ Real.log (k' i)
  have hexp_K' : (fun i : V ↦ Real.exp (K' i)) = k' :=
    funext fun i ↦ Real.exp_log (hk'_metric.2.1 i)
  have hK'_curv : totalGeodesicCurvature T K' = Lhat := by
    rw [totalGeodesicCurvature_def, hexp_K']; exact hk'_eq
  have hKK' : K' = K := hK_uniq K' hK'_curv
  have hkk' : k' = k := by rw [← hexp_K', hKK']
  rcases hk'_metric.eq_canonical with ⟨rfl, rfl, -⟩
  rw [hkk']
  exact ⟨rfl, rfl, rfl⟩

/-- Characterization of prescribed total geodesic curvatures realized by generalized hyperbolic
circle packing metrics `(I₁, I₂, k)` on `T`: existence holds if and only if
`Lhat ∈ curvaturePolytope T`. -/
theorem exists_genHypCirclePackingMetric_iff_mem_curvaturePolytope
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ} :
    (∃ (I₁ I₂ : Finset V) (k : V → ℝ),
      IsGenHypCirclePackingMetric I₁ I₂ k ∧ totalGeodesicCurvatureOfCurv T k = Lhat) ↔
      Lhat ∈ curvaturePolytope T := by
  constructor
  · rintro ⟨_, _, k, hk, rfl⟩
    exact totalGeodesicCurvatureOfCurv_mem_curvaturePolytope T hk.2.1
  · intro hL
    obtain ⟨I₁, I₂, k, h, -⟩ := existsUnique_genHypCirclePackingMetric_of_mem_curvaturePolytope hL
    exact ⟨I₁, I₂, k, h⟩

end ExistenceAndRigidity

/-! ### 4. Shifted Global Packing Energy $\mathcal{E}(K)$ -/

section PackingEnergy

/-- Shifted global packing energy
$\mathcal{E}(K) = \Psi_{L(\widehat{K})}(K) - \Psi_{L(\widehat{K})}(\widehat{K})$ centered at an
equilibrium log-curvature vector `Khat : V → ℝ`. -/
noncomputable def packingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat K : V → ℝ) : ℝ :=
  variationalFunctional T (totalGeodesicCurvature T Khat) K -
    variationalFunctional T (totalGeodesicCurvature T Khat) Khat

/-- Definitional unfolding of `packingEnergy`. -/
lemma packingEnergy_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat K : V → ℝ) :
    packingEnergy T Khat K =
      variationalFunctional T (totalGeodesicCurvature T Khat) K -
        variationalFunctional T (totalGeodesicCurvature T Khat) Khat := rfl

/-- Smoothness ($C^\infty$) of `packingEnergy T Khat` on `V → ℝ`. -/
theorem contDiff_packingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (packingEnergy T Khat) :=
  (contDiff_variationalFunctional T (totalGeodesicCurvature T Khat)).sub contDiff_const

/-- Normalization `packingEnergy T Khat Khat = 0` at the equilibrium `Khat`. -/
@[simp, grind =]
theorem packingEnergy_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat : V → ℝ) :
    packingEnergy T Khat Khat = 0 :=
  sub_self _

/-- Fréchet derivative of `packingEnergy T Khat` at `K`:
$\nabla \mathcal{E}(K) = L(K) - L(\widehat{K})$. -/
theorem hasFDerivAt_packingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat K : V → ℝ) :
    HasFDerivAt (packingEnergy T Khat)
      (∑ i : V, (totalGeodesicCurvature T K i - totalGeodesicCurvature T Khat i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) K :=
  (hasFDerivAt_variationalFunctional T (totalGeodesicCurvature T Khat) K).sub_const _

/-- Line-integral representation
$\mathcal{E}(K) = \int_0^1 \sum_{i \in V} (L_i(\widehat{K} + \tau(K - \widehat{K})) -
L_i(\widehat{K})) (K_i - \widehat{K}_i)\, d\tau$. -/
theorem packingEnergy_eq_lineIntegral {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat K : V → ℝ) :
    packingEnergy T Khat K =
      ∫ τ in (0 : ℝ)..1, ∑ i : V,
        (totalGeodesicCurvature T (Khat + τ • (K - Khat)) i -
          totalGeodesicCurvature T Khat i) * (K i - Khat i) := by
  let d : V → ℝ := K - Khat
  let φ : ℝ → ℝ := fun τ ↦ packingEnergy T Khat (Khat + τ • d)
  let φ' : ℝ → ℝ := fun τ ↦
    ∑ i : V, (totalGeodesicCurvature T (Khat + τ • d) i - totalGeodesicCurvature T Khat i) * d i
  have hderiv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ Khat + s • d) d τ := by
      simpa using ((hasDerivAt_id τ).smul_const d).const_add Khat
    refine ((hasFDerivAt_packingEnergy T Khat (Khat + τ • d)).comp_hasDerivAt τ hline).congr_deriv
      ?_
    simp [φ', ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hcont : Continuous φ' := by
    refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
    exact (((contDiff_totalGeodesicCurvature_apply T i).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).mul
      continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hderiv τ) (hcont.intervalIntegrable 0 1)
  have h0 : φ 0 = 0 := by simp [φ]
  have h1 : φ 1 = packingEnergy T Khat K := by simp [φ, d]
  change packingEnergy T Khat K = ∫ τ in (0 : ℝ)..1, φ' τ
  rw [hFTC, h1, h0, sub_zero]

/-- Strict convexity of `packingEnergy T Khat` on `Set.univ : Set (V → ℝ)`. -/
theorem strictConvexOn_packingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat : V → ℝ) :
    StrictConvexOn ℝ Set.univ (packingEnergy T Khat) := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hvf := (strictConvexOn_variationalFunctional T (totalGeodesicCurvature T Khat)).2
    hx hy hxy ha hb hab
  simp only [packingEnergy_def, smul_eq_mul] at hvf ⊢
  linear_combination hvf + variationalFunctional T (totalGeodesicCurvature T Khat) Khat * hab

/-- Strict positivity `0 < packingEnergy T Khat K` away from the equilibrium `Khat`. -/
theorem packingEnergy_pos_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {Khat K : V → ℝ} (hK : K ≠ Khat) :
    0 < packingEnergy T Khat K := by
  rw [packingEnergy_eq_lineIntegral]
  let d : V → ℝ := K - Khat
  have hd : d ≠ 0 := sub_ne_zero.mpr hK
  let h : ℝ → ℝ := fun τ ↦
    ∑ i : V, (totalGeodesicCurvature T (Khat + τ • d) i - totalGeodesicCurvature T Khat i) * d i
  have hh_eq : h = fun τ ↦
      (∑ i : V, d i * totalGeodesicCurvature T (Khat + τ • d) i) -
        ∑ i : V, d i * totalGeodesicCurvature T Khat i := by
    ext τ
    dsimp [h]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hh_sm : StrictMono h := by
    intro s₁ s₂ hs
    have hlt := strictMono_sum_mul_totalGeodesicCurvature_line T Khat hd hs
    rw [hh_eq]; linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hh_cont : Continuous h := by
    refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
    exact (((contDiff_totalGeodesicCurvature_apply T i).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).mul
      continuous_const
  have hint1 : 0 ≤ ∫ τ in (0 : ℝ)..(1 / 2), h τ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const (hh_cont.intervalIntegrable 0 (1 / 2))
      fun τ hτ ↦ hh0 ▸ hh_sm.monotone hτ.1
    simpa using hmono
  have hint2 : (1 / 2 : ℝ) * h (1 / 2) ≤ ∫ τ in (1 / 2 : ℝ)..1, h τ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      intervalIntegrable_const (hh_cont.intervalIntegrable (1 / 2) 1)
      fun τ hτ ↦ hh_sm.monotone hτ.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hh_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  have hpos_half : 0 < h (1 / 2) := hh0 ▸ hh_sm (by norm_num : (0 : ℝ) < 1 / 2)
  change 0 < ∫ τ in (0 : ℝ)..1, h τ
  rw [hsplit]
  linarith

/-- Nonnegativity `0 ≤ packingEnergy T Khat K` for every `K : V → ℝ`. -/
theorem packingEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat K : V → ℝ) :
    0 ≤ packingEnergy T Khat K := by
  rcases eq_or_ne K Khat with rfl | hne
  · simp
  · exact (packingEnergy_pos_of_ne T hne).le

/-- Characterization `packingEnergy T Khat K = 0 ↔ K = Khat` of the global minimum of
`packingEnergy T Khat`. -/
@[simp, grind =]
theorem packingEnergy_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Khat K : V → ℝ} :
    packingEnergy T Khat K = 0 ↔ K = Khat := by
  constructor
  · intro h0; by_contra hne; exact (packingEnergy_pos_of_ne T hne).ne' h0
  · rintro rfl; exact packingEnergy_self T K

/-- Properness / coercivity `packingEnergy T Khat K → +∞` as `‖K‖ → +∞`. -/
theorem tendsto_packingEnergy_cobounded_atTop {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat : V → ℝ) :
    Tendsto (packingEnergy T Khat) (Bornology.cobounded (V → ℝ)) atTop := by
  have heq : packingEnergy T Khat = fun K ↦
      variationalFunctional T (totalGeodesicCurvature T Khat) K +
        (-variationalFunctional T (totalGeodesicCurvature T Khat) Khat) := by
    ext K; simp [packingEnergy_def, sub_eq_add_neg]
  rw [heq]
  exact (tendsto_variationalFunctional_cobounded_atTop
    (totalGeodesicCurvature_mem_curvaturePolytope T Khat)).atTop_add tendsto_const_nhds

/-- Compactness of every sublevel set `{K | packingEnergy T Khat K ≤ c}` on `V → ℝ`. -/
theorem isCompact_sublevel_packingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Khat : V → ℝ) (c : ℝ) :
    IsCompact {K : V → ℝ | packingEnergy T Khat K ≤ c} := by
  have hset : {K : V → ℝ | packingEnergy T Khat K ≤ c} =
      {K : V → ℝ | variationalFunctional T (totalGeodesicCurvature T Khat) K ≤
        c + variationalFunctional T (totalGeodesicCurvature T Khat) Khat} := by
    ext K; simp [packingEnergy_def]
  rw [hset]
  exact isCompact_sublevel_variationalFunctional
    (totalGeodesicCurvature_mem_curvaturePolytope T Khat) _

end PackingEnergy

end Papers.arxiv_2309_08901
