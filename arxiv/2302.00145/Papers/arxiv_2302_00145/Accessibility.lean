module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# The Jakubczyk–Sontag Accessibility Theorem for Smooth Discrete-Time Systems

Formalizes the Jakubczyk–Sontag accessibility criterion (`main.tex:824-851`) for discrete-time
smooth diffeomorphism-valued control systems on finite-dimensional boundaryless smooth real
manifolds (`smoothControlSystem`, `revF`, `contMDiffOn_uncurry_revF`, `forwardGen`, `backwardGen`,
`adForwardVec`, `adBackwardVec`, `gammaPlusSpan`, `gammaMinusSpan`, `jakubczykSontag_forward`,
`jakubczykSontag_backward`, `jakubczykSontag_accessible`, and `example_jakubczykSontag`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter Set Topology
open scoped ContDiff Manifold

/-- Finite-horizon trajectory map `G_k(x, w) = φ(k, x, w)` for a transition map `f`. -/
def finTraj_smooth {M V : Type*} (f : M → V → M) : (k : ℕ) → M → (Fin k → V) → M
  | 0, x, _ => x
  | k + 1, x, w => f (finTraj_smooth f k x (Fin.init w)) (w (Fin.last k))
@[simp] theorem finTraj_smooth_zero {M V : Type*} (f : M → V → M) (x : M) (w : Fin 0 → V) :
    finTraj_smooth f 0 x w = x := by simp [finTraj_smooth]
@[simp] theorem finTraj_smooth_succ {M V : Type*} (f : M → V → M) (k : ℕ) (x : M)
    (w : Fin (k + 1) → V) :
    finTraj_smooth f (k + 1) x w = f (finTraj_smooth f k x (Fin.init w)) (w (Fin.last k)) := by
  simp [finTraj_smooth]
private theorem finTraj_smooth_cons {M V : Type*} (g : M → V → M) :
    ∀ (k : ℕ) (x : M) (w : Fin (k + 1) → V),
      finTraj_smooth g (k + 1) x w = finTraj_smooth g k (g x (w 0)) (Fin.tail w)
  | 0, x, w => by simp [finTraj_smooth]
  | k + 1, x, w => by
    rw [finTraj_smooth_succ, finTraj_smooth_cons g k, finTraj_smooth_succ]; congr 1
private theorem finTraj_smooth_append {M V : Type*} (f : M → V → M) (k : ℕ) :
    ∀ (m : ℕ) (x : M) (u : Fin k → V) (w : Fin m → V),
      finTraj_smooth f (k + m) x (Fin.append u w) = finTraj_smooth f m (finTraj_smooth f k x u) w
  | 0, x, u, w => congrArg (finTraj_smooth f k x) (funext (Fin.append_left u w))
  | m + 1, x, u, w => by
    have hinit : Fin.init (Fin.append u w : Fin (Nat.succ (k + m)) → V) =
        Fin.append u (Fin.init w) := funext <| Fin.addCases
      (fun a ↦ by rw [Fin.append_left]; exact Fin.append_left u w a)
      (fun b ↦ by rw [Fin.append_right]; exact Fin.append_right u w b.castSucc)
    change finTraj_smooth f (Nat.succ (k + m)) x (Fin.append u w) = _
    rw [finTraj_smooth_succ, hinit, show (Fin.append u w : Fin (Nat.succ (k + m)) → V)
      (Fin.last (k + m)) = w (Fin.last m) from Fin.append_right u w (Fin.last m),
      finTraj_smooth_append f k m x u _, finTraj_smooth_succ]

section SmoothSystem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth discrete-time control system `x_{k+1} = f(x_k, u_k)` on `M` with control range
`U ⊆ O` (`main.tex:273-277, 839`). -/
def smoothControlSystem {V : Type*} [TopologicalSpace V] [Zero V] {U O : Set V} (hU_sub : U ⊆ O)
    (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) : DiscreteControlSystem M U where
  nonempty_U := ⟨0, mem_of_mem_nhds hU_nhds⟩; f := f
  continuous_f u hu := (show (fun x ↦ f x u) = ⇑(φ u (hU_sub hu)) from
    funext fun x ↦ (hφ u _ x).symm) ▸ (φ u (hU_sub hu)).continuous

@[simp] theorem smoothControlSystem_f {V : Type*} [TopologicalSpace V] [Zero V] {U O : Set V}
    (hU_sub : U ⊆ O) (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) :
    (smoothControlSystem hU_sub hU_nhds f φ hφ).f = f := by rfl

/-- Reversed state-transition map `revF x u = (φ u hu).symm x` on `O` (`main.tex:827, 829`). -/
noncomputable def revF {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (x : M) (u : V) : M := by classical exact if hu : u ∈ O then (φ u hu).symm x else x
@[simp] theorem revF_of_mem {V : Type*} {O : Set V} (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    {x : M} {u : V} (hu : u ∈ O) : revF O φ x u = (φ u hu).symm x := by classical simp [revF, hu]

/-- The reversed diffeomorphism family `φ_rev u hu = (φ u hu).symm`. -/
noncomputable def φ_rev {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (u : V) (hu : u ∈ O) : M ≃ₘ^∞⟮I, I⟯ M := (φ u hu).symm
@[simp] theorem φ_rev_apply {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (u : V) (hu : u ∈ O) (x : M) : φ_rev O φ u hu x = (φ u hu).symm x := by rfl
@[simp] theorem φ_rev_symm_apply {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (u : V) (hu : u ∈ O) (x : M) : (φ_rev O φ u hu).symm x = φ u hu x := by rfl
theorem hφ_rev {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (u : V) (hu : u ∈ O) (x : M) : φ_rev O φ u hu x = revF O φ x u := by
  simp [φ_rev, revF_of_mem φ hu]

/-- Joint smoothness of `(y, u) ↦ revF O φ y u` on `Set.univ ×ˢ O`, proved via the manifold
inverse function theorem on `(x, u) ↦ (f x u, u)`. -/
theorem contMDiffOn_uncurry_revF
    [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {O : Set V} (hO_open : IsOpen O) (f : M → V → M)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) :
    ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry (revF O φ)) (Set.univ ×ˢ O) := by
  let F : M × V → M × V := fun p ↦ (f p.1 p.2, p.2)
  have hF_open : IsOpen (Set.univ ×ˢ O : Set (M × V)) := isOpen_univ.prod hO_open
  intro ⟨y, u⟩ ⟨_, hu⟩; refine ContMDiffAt.contMDiffWithinAt ?_
  let x : M := (φ u hu).symm y; have hxu : (x, u) ∈ (Set.univ ×ˢ O : Set (M × V)) := ⟨trivial, hu⟩
  have hf_at := (hf_smooth.contMDiffAt (hF_open.mem_nhds hxu)).mdifferentiableAt (by simp)
  let L₁ : (E × V) →L[ℝ] E := mfderiv (I.prod 𝓘(ℝ, V)) I (Function.uncurry f) (x, u)
  let A : E ≃L[ℝ] E := ((φ u hu).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  have hsplit (a : E) (b : V) : L₁ (a, b) = A a + L₁ (0, b) := by
    have hs := hf_at.hasMFDerivAt.comp x
      ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (c := u) (x := x)))
    rw [show Function.uncurry f ∘ (fun z : M ↦ (id z, u)) = ⇑(φ u hu) from
      funext fun z ↦ (hφ u hu z).symm] at hs
    have hm : mfderiv I I (⇑(φ u hu)) x a = L₁ (a, 0) :=
      congrArg (fun T : E →L[ℝ] E ↦ T a) hs.mfderiv
    rw [show A a = mfderiv I I (⇑(φ u hu)) x a from rfl, hm]
    simpa using L₁.map_add (a, (0 : V)) ((0 : E), b)
  let e : TangentSpace (I.prod 𝓘(ℝ, V)) (x, u) ≃L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, V)) (F (x, u)) :=
    { toFun := fun p : E × V ↦ (L₁ p, p.2)
      invFun := fun q : E × V ↦ (A.symm (q.1 - L₁ (0, q.2)), q.2)
      left_inv := fun ⟨v, w⟩ ↦ Prod.ext (by dsimp; rw [hsplit]; simp) rfl
      right_inv := fun ⟨v', w'⟩ ↦ Prod.ext (by dsimp; rw [hsplit]; simp) rfl
      map_add' := fun _ _ ↦ Prod.ext (L₁.map_add _ _) rfl
      map_smul' := fun _ _ ↦ Prod.ext (L₁.map_smul _ _) rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hF_deriv : HasMFDerivAt (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) F (x, u)
      (L₁.prod (ContinuousLinearMap.snd ℝ E V)) := hf_at.hasMFDerivAt.prodMk (hasMFDerivAt_snd _)
  have he_eq : (e : _ →L[ℝ] _) = mfderiv (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) F (x, u) := by
    rw [hF_deriv.mfderiv]; ext ⟨v, w⟩; rfl
  have hloc := TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (hf_smooth.prodMk contMDiffOn_snd)
    hF_open hxu BoundarylessManifold.isInteriorPoint (by simp) he_eq
  have hyu_mem : (y, u) ∈ hloc.localInverse.source :=
    (by simp [F, ← hφ u hu x, x] : F (x, u) = (y, u)) ▸ hloc.localInverse_mem_source
  refine (contMDiffAt_fst.comp (y, u) (hloc.contMDiffOn_localInverse.contMDiffAt
    (hloc.localInverse.open_source.mem_nhds hyu_mem))).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem (hloc.localInverse.open_source.mem_nhds hyu_mem)
    (hF_open.mem_nhds ⟨trivial, hu⟩)] with ⟨z, v⟩ ⟨hz_src, _, hvO⟩
  have hr := hloc.localInverse_right_inv hz_src
  have h1 : f (hloc.localInverse (z, v)).1 (hloc.localInverse (z, v)).2 = z := congrArg Prod.fst hr
  rw [congrArg Prod.snd hr, ← hφ v hvO] at h1; rw [Function.uncurry_apply_pair, revF_of_mem φ hvO]
  exact (congrArg (φ v hvO).symm h1).symm.trans ((φ v hvO).symm_apply_apply _)

@[simp] theorem smoothControlSystem_finTraj {V : Type*} [TopologicalSpace V] [Zero V]
    {U O : Set V} (hU_sub : U ⊆ O) (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u)
    (k : ℕ) (x : M) (w : Fin k → V) :
    (smoothControlSystem hU_sub hU_nhds f φ hφ).finTraj k x w = finTraj_smooth f k x w := by
  induction k with
  | zero => simp
  | succ k ih => rw [DiscreteControlSystem.finTraj_succ, finTraj_smooth_succ, ih]; rfl

/-- Fixed-control trajectory diffeomorphism `x ↦ finTraj_smooth f k x w` (`w : Fin k → O`). -/
noncomputable def finTrajDiffeo (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) : (k : ℕ) → (w : Fin k → V) → (∀ i, w i ∈ O) → M ≃ₘ^∞⟮I, I⟯ M
  | 0, _, _ => Diffeomorph.refl I M ∞
  | k + 1, w, hw => (finTrajDiffeo I O φ k (Fin.init w) (fun i ↦ hw i.castSucc)).trans
      (φ (w (Fin.last k)) (hw (Fin.last k)))

@[simp] theorem finTrajDiffeo_zero (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (w : Fin 0 → V) (hw : ∀ i, w i ∈ O) :
    finTrajDiffeo I O φ 0 w hw = Diffeomorph.refl I M ∞ := by rfl

@[simp] theorem finTrajDiffeo_succ (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (w : Fin (k + 1) → V) (hw : ∀ i, w i ∈ O) :
    finTrajDiffeo I O φ (k + 1) w hw =
      (finTrajDiffeo I O φ k (Fin.init w) (fun i ↦ hw i.castSucc)).trans
        (φ (w (Fin.last k)) (hw (Fin.last k))) := by rfl

@[simp] theorem finTrajDiffeo_apply (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (k : ℕ) (w : Fin k → V) (hw : ∀ i, w i ∈ O)
    (x : M) : finTrajDiffeo I O φ k w hw x = finTraj_smooth f k x w := by
  induction k with
  | zero => simp [finTrajDiffeo]
  | succ k ih =>
    simp only [finTrajDiffeo, Diffeomorph.coe_trans, Function.comp_apply, finTraj_smooth_succ]
    rw [ih (Fin.init w) (fun i ↦ hw i.castSucc), hφ]

theorem finTrajDiffeo_one_symm (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (w : Fin 1 → V) (hw : ∀ i, w i ∈ O) (x : M) :
    (finTrajDiffeo I O φ 1 w hw).symm x = (φ (w 0) (hw 0)).symm x := by
  simp [finTrajDiffeo]

theorem finTrajDiffeo_two_symm (I : ModelWithCorners ℝ E H) {V : Type*} (O : Set V)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ O) (x : M) :
    (finTrajDiffeo I O φ 2 w hw).symm x = (φ (w 0) (hw 0)).symm ((φ (w 1) (hw 1)).symm x) := by
  simp [finTrajDiffeo, Fin.init]

private theorem finTrajDiffeo_symm_eq_finTraj_smooth_rev (I : ModelWithCorners ℝ E H)
    {V : Type*} (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (w : Fin k → V)
    (hw : ∀ i, w i ∈ O) (x : M) : (finTrajDiffeo I O φ k w hw).symm x =
      finTraj_smooth (revF O φ) k x (fun i ↦ w (Fin.rev i)) := by
  induction k generalizing x with
  | zero => simp [finTrajDiffeo]
  | succ k ih =>
    simp only [finTrajDiffeo, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply]
    rw [ih (Fin.init w) (fun i ↦ hw i.castSucc), finTraj_smooth_cons, Fin.rev_zero,
      revF_of_mem φ (hw (Fin.last k))]; congr 1; ext i; simp [Fin.init, Fin.tail, Fin.rev_succ]
private noncomputable def initCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    (Fin (k + 1) → V) →L[ℝ] (Fin k → V) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) i.castSucc
private noncomputable def lastCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    (Fin (k + 1) → V) →L[ℝ] V := ContinuousLinearMap.proj (R := ℝ) (Fin.last k)

/-- Joint smoothness of `(x, w) ↦ finTraj_smooth f k x w` on `Set.univ ×ˢ O^k`. -/
theorem contMDiffOn_finTraj_smooth (I : ModelWithCorners ℝ E H)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (O : Set V) (f : M → V → M)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O)) (k : ℕ) :
    ContMDiffOn (I.prod 𝓘(ℝ, Fin k → V)) I ∞
      (fun p : M × (Fin k → V) ↦ finTraj_smooth f k p.1 p.2)
      (Set.univ ×ˢ (Set.univ.pi fun _ ↦ O)) := by
  induction k with
  | zero => simpa [finTraj_smooth] using contMDiffOn_fst
  | succ k ih =>
    have htraj : ContMDiffOn (I.prod 𝓘(ℝ, Fin (k + 1) → V)) I ∞
        (fun p : M × (Fin (k + 1) → V) ↦ finTraj_smooth f k p.1 (Fin.init p.2))
        (Set.univ ×ˢ (Set.univ.pi fun _ ↦ O)) :=
      ih.comp (contMDiff_fst.prodMk ((initCLM V k).contMDiff.comp contMDiff_snd)).contMDiffOn
        fun _ hp ↦ ⟨trivial, fun i _ ↦ hp.2 i.castSucc trivial⟩
    exact hf_smooth.comp (htraj.prodMk ((lastCLM V k).contMDiff.comp contMDiff_snd).contMDiffOn)
      fun _ hp ↦ ⟨trivial, hp.2 (Fin.last k) trivial⟩

end SmoothSystem

section GeneratorsAndDifferential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem eq_rec_tangent_eq {y x : M} (h : y = x) (v : TangentSpace I y) :
    ((h ▸ v : TangentSpace I x) : E) = (v : E) := by subst h; rfl
private theorem mfderiv_comp_apply_eq {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃] {z : M₁} {y : M₂} (g : M₂ → M₃) (h : M₁ → M₂)
    (hg : MDifferentiableAt I₂ I₃ g y) (hh : MDifferentiableAt I₁ I₂ h z) (heq : h z = y)
    (w : TangentSpace I₁ z) : (mfderiv I₁ I₃ (g ∘ h) z w : E₃) =
      mfderiv I₂ I₃ g y (tangentSpaceCast I₂ (h z) y (mfderiv I₁ I₂ h z w)) := by
  subst heq; rw [mfderiv_comp z hg hh, ContinuousLinearMap.comp_apply]; rfl

/-- Forward infinitesimal generator `X^+_u(x)(δ) = ∂_v|_{v=u} (f_u⁻¹ ∘ f_v)(x)(δ)`
(`main.tex:826`). -/
noncomputable def forwardGen (O : Set V) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u)
    (u : V) (hu : u ∈ O) (x : M) (δ : V) : TangentSpace I x :=
  have hx : (φ u hu).symm (f x u) = x := by rw [← hφ u hu x, (φ u hu).symm_apply_apply]
  hx ▸ mfderiv 𝓘(ℝ, V) I (fun v ↦ (φ u hu).symm (f x v)) u δ
theorem forwardGen_eq_mfderiv {O : Set V} {f : M → V → M} {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M}
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (u : V) (hu : u ∈ O) (x : M) (δ : V) :
    (forwardGen I O f φ hφ u hu x δ : E) =
      mfderiv 𝓘(ℝ, V) I (fun v ↦ (φ u hu).symm (f x v)) u δ := eq_rec_tangent_eq I _ _

/-- Backward infinitesimal generator `X^-_u(x)(δ) = ∂_v|_{v=u} (f_u ∘ f_v⁻¹)(x)(δ)`
(`main.tex:827`). -/
noncomputable def backwardGen (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (u : V) (hu : u ∈ O) (x : M) (δ : V) : TangentSpace I x := by
  classical
  have hx : (if hv : u ∈ O then φ u hu ((φ u hv).symm x) else x) = x := by simp [hu]
  exact hx ▸ mfderiv 𝓘(ℝ, V) I (fun v ↦ if hv : v ∈ O then φ u hu ((φ v hv).symm x) else x) u δ

theorem backwardGen_eq_mfderiv_of_eventuallyEq {O : Set V} (hO_open : IsOpen O)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) {u : V} (hu : u ∈ O) (x : M) (δ : V)
    {ψ : V → M} (hψ : ∀ᶠ v in 𝓝 u, ∃ hv : v ∈ O, ψ v = φ u hu ((φ v hv).symm x)) :
    (backwardGen I O φ u hu x δ : E) = mfderiv 𝓘(ℝ, V) I ψ u δ := by
  classical
  dsimp only [backwardGen]; rw [eq_rec_tangent_eq]
  refine congrArg (fun L : V →L[ℝ] E ↦ L δ) (Filter.EventuallyEq.mfderiv_eq ?_)
  filter_upwards [hO_open.mem_nhds hu, hψ] with v hvO ⟨_, hv_eq⟩
  simp only [hvO, ↓reduceDIte, hv_eq]

/-- Adjoint-transported forward vector
`(d(finTraj_smooth k · w)_x)⁻¹ X^+_{u₀}(finTraj_smooth k x w)(δ)` (`main.tex:828`). -/
noncomputable def adForwardVec (O : Set V) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) {k : ℕ} (w : Fin k → V)
    (hw : ∀ i, w i ∈ O) (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) (δ : V) : TangentSpace I x :=
  let Φ := finTrajDiffeo I O φ k w hw
  have hx : Φ.symm (finTraj_smooth f k x w) = x := by
    rw [← finTrajDiffeo_apply I O f φ hφ k w hw x, Φ.symm_apply_apply]
  hx ▸ mfderiv I I Φ.symm (finTraj_smooth f k x w)
    (forwardGen I O f φ hφ u₀ hu₀ (finTraj_smooth f k x w) δ)
theorem adForwardVec_eq_mfderiv {O : Set V} {f : M → V → M} {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M}
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) {k : ℕ} (w : Fin k → V) (hw : ∀ i, w i ∈ O)
    (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) (δ : V) :
    (adForwardVec I O f φ hφ w hw u₀ hu₀ x δ : E) =
      mfderiv I I (finTrajDiffeo I O φ k w hw).symm (finTraj_smooth f k x w)
        (forwardGen I O f φ hφ u₀ hu₀ (finTraj_smooth f k x w) δ) := eq_rec_tangent_eq I _ _
private theorem adForwardVec_zero {O : Set V} {f : M → V → M} {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M}
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) {k : ℕ} (w : Fin k → V) (hw : ∀ i, w i ∈ O)
    (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) : adForwardVec I O f φ hφ w hw u₀ hu₀ x 0 = 0 := by
  have hz : forwardGen I O f φ hφ u₀ hu₀ (finTraj_smooth f k x w) 0 = 0 :=
    (by rw [forwardGen_eq_mfderiv]
        change (mfderiv 𝓘(ℝ, V) I _ u₀ (0 : TangentSpace 𝓘(ℝ, V) u₀) : E) = 0; rw [map_zero] :
      (forwardGen I O f φ hφ u₀ hu₀ (finTraj_smooth f k x w) 0 : E) = 0)
  exact (by rw [adForwardVec_eq_mfderiv, hz, map_zero]; rfl :
    (adForwardVec I O f φ hφ w hw u₀ hu₀ x 0 : E) = (0 : E))

/-- Adjoint-transported backward vector for reversed trajectories and `X^-_{u₀}`
(`main.tex:829`). -/
noncomputable def adBackwardVec (O : Set V) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    {k : ℕ} (w : Fin k → V) (hw : ∀ i, w i ∈ O) (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) (δ : V) :
    TangentSpace I x :=
  let Φ := finTrajDiffeo I O (φ_rev O φ) k w hw
  have hx : Φ.symm (finTraj_smooth (revF O φ) k x w) = x := by
    rw [← finTrajDiffeo_apply I O (revF O φ) (φ_rev O φ) (hφ_rev O φ) k w hw x, Φ.symm_apply_apply]
  hx ▸ mfderiv I I Φ.symm (finTraj_smooth (revF O φ) k x w)
    (backwardGen I O φ u₀ hu₀ (finTraj_smooth (revF O φ) k x w) δ)
theorem adBackwardVec_eq_mfderiv {O : Set V} (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    {k : ℕ} (w : Fin k → V) (hw : ∀ i, w i ∈ O) (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) (δ : V) :
    (adBackwardVec I O φ w hw u₀ hu₀ x δ : E) =
      mfderiv I I (finTrajDiffeo I O (φ_rev O φ) k w hw).symm
        (finTraj_smooth (revF O φ) k x w)
        (backwardGen I O φ u₀ hu₀ (finTraj_smooth (revF O φ) k x w) δ) :=
  eq_rec_tangent_eq I _ _
private theorem adForwardVec_rev_eq_adBackwardVec {O : Set V} (hO_open : IsOpen O)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) {k : ℕ} (w : Fin k → V) (hw : ∀ i, w i ∈ O)
    (u₀ : V) (hu₀ : u₀ ∈ O) (x : M) (δ : V) :
    adForwardVec I O (revF O φ) (φ_rev O φ) (hφ_rev O φ) w hw u₀ hu₀ x δ =
      adBackwardVec I O φ w hw u₀ hu₀ x δ := by
  classical
  have hgen : forwardGen I O (revF O φ) (φ_rev O φ) (hφ_rev O φ) u₀ hu₀
      (finTraj_smooth (revF O φ) k x w) δ =
      backwardGen I O φ u₀ hu₀ (finTraj_smooth (revF O φ) k x w) δ := by
    rw [forwardGen_eq_mfderiv]; dsimp only [backwardGen]; rw [eq_rec_tangent_eq]
    refine congrArg (fun L : V →L[ℝ] E ↦ L δ) (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [hO_open.mem_nhds hu₀] with v hv; simp [φ_rev, hv]; rfl
  rw [adForwardVec_eq_mfderiv]; dsimp only [adBackwardVec]; rw [eq_rec_tangent_eq, hgen]

/-- Tangent subspace `Γ^+(x) ⊆ T_x M` spanned by all `adForwardVec` vectors
(`main.tex:833, 837`). -/
noncomputable def gammaPlusSpan (U O : Set V) (hU_sub : U ⊆ O) (f : M → V → M)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ {v | ∃ (k : ℕ) (w : Fin k → U) (u₀ : U) (δ : V),
    v = adForwardVec I O f φ hφ (fun i ↦ (w i).1) (fun i ↦ hU_sub (w i).2)
      u₀.1 (hU_sub u₀.2) x δ}

theorem adForwardVec_mem_gammaPlusSpan {U O : Set V} (hU_sub : U ⊆ O) {f : M → V → M}
    {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M} (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u)
    {k : ℕ} (w : Fin k → U) (u₀ : U) (x : M) (δ : V) :
    adForwardVec I O f φ hφ (fun i ↦ (w i).1) (fun i ↦ hU_sub (w i).2)
      u₀.1 (hU_sub u₀.2) x δ ∈ gammaPlusSpan I U O hU_sub f φ hφ x :=
  Submodule.subset_span ⟨k, w, u₀, δ, rfl⟩

/-- Tangent subspace `Γ^-(x) ⊆ T_x M` spanned by all `adBackwardVec` vectors (`main.tex:834`). -/
noncomputable def gammaMinusSpan (U O : Set V) (hU_sub : U ⊆ O) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ {v | ∃ (k : ℕ) (w : Fin k → U) (u₀ : U) (δ : V),
    v = adBackwardVec I O φ (fun i ↦ (w i).1) (fun i ↦ hU_sub (w i).2)
      u₀.1 (hU_sub u₀.2) x δ}

theorem adBackwardVec_mem_gammaMinusSpan {U O : Set V} (hU_sub : U ⊆ O)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) {k : ℕ} (w : Fin k → U) (u₀ : U) (x : M) (δ : V) :
    adBackwardVec I O φ (fun i ↦ (w i).1) (fun i ↦ hU_sub (w i).2)
      u₀.1 (hU_sub u₀.2) x δ ∈ gammaMinusSpan I U O hU_sub φ x :=
  Submodule.subset_span ⟨k, w, u₀, δ, rfl⟩

section DiffHelpers
variable {O : Set V} {f : M → V → M} {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M}

private theorem contMDiffAt_finTraj_eval (hO_open : IsOpen O)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (k : ℕ) (x : M) (u : Fin k → V) (hu : ∀ i, u i ∈ O) :
    ContMDiffAt 𝓘(ℝ, Fin k → V) I ∞ (fun w ↦ finTraj_smooth f k x w) u :=
  ((contMDiffOn_finTraj_smooth I O f hf_smooth k).contMDiffAt ((isOpen_univ.prod
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ hO_open)).mem_nhds ⟨trivial, fun i _ ↦ hu i⟩)).comp
    u (contMDiffAt_const.prodMk contMDiffAt_id)
private theorem mfderiv_finTraj_smooth_apply
    (hO_open : IsOpen O)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (k : ℕ) (u : Fin k → V)
    (hu : ∀ i, u i ∈ O) (x : M) (δ : Fin k → V) :
    tangentSpaceCast I ((finTrajDiffeo I O φ k u hu).symm (finTraj_smooth f k x u)) x
      (mfderiv I I (finTrajDiffeo I O φ k u hu).symm (finTraj_smooth f k x u)
        (mfderiv 𝓘(ℝ, Fin k → V) I (fun w ↦ finTraj_smooth f k x w) u δ)) =
      ∑ j : Fin k, adForwardVec I O f φ hφ (fun i : Fin j.1 ↦ u (Fin.castLE j.isLt.le i))
        (fun _ ↦ hu _) (u j) (hu j) x (δ j) := by
  induction k with
  | zero =>
    have hz : mfderiv 𝓘(ℝ, Fin 0 → V) I (fun w ↦ finTraj_smooth f 0 x w) u δ = 0 := by
      rw [Subsingleton.elim (δ : TangentSpace 𝓘(ℝ, Fin 0 → V) u) 0]; exact map_zero _
    rw [hz, map_zero, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    let u₀ := Fin.init u; have hu₀ : ∀ i, u₀ i ∈ O := fun i ↦ hu i.castSucc
    let v := u (Fin.last k); have hv : v ∈ O := hu (Fin.last k); let y := finTraj_smooth f k x u₀
    let Φv := φ v hv; let Φk := finTrajDiffeo I O φ k u₀ hu₀
    let Φk1 := finTrajDiffeo I O φ (k + 1) u hu
    have hg1 := ((contMDiffAt_finTraj_eval I hO_open hf_smooth k x u₀ hu₀).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp u (initCLM V k).hasFDerivAt.hasMFDerivAt
    have hf_at : MDifferentiableAt (I.prod 𝓘(ℝ, V)) I (Function.uncurry f) (y, v) :=
      (hf_smooth.contMDiffAt ((isOpen_univ.prod hO_open).mem_nhds ⟨trivial, hv⟩)).mdifferentiableAt
        (by simp)
    let L : TangentSpace (I.prod 𝓘(ℝ, V)) (y, v) →L[ℝ] TangentSpace I (f y v) :=
      mfderiv (I.prod 𝓘(ℝ, V)) I (Function.uncurry f) (y, v)
    let dg : TangentSpace I y :=
      mfderiv 𝓘(ℝ, Fin k → V) I (fun w' ↦ finTraj_smooth f k x w') u₀ (Fin.init δ)
    let p₁ : E × V := (dg, 0); let p₂ : E × V := (0, δ (Fin.last k))
    have hcomp_w : mfderiv 𝓘(ℝ, Fin (k + 1) → V) I (fun w ↦ finTraj_smooth f (k + 1) x w) u δ =
        L p₁ + L p₂ := (congrArg (fun T : (Fin (k + 1) → V) →L[ℝ] E ↦ T δ)
      (hf_at.hasMFDerivAt.comp u (hg1.prodMk (lastCLM V k).hasFDerivAt.hasMFDerivAt)).mfderiv).trans
      ((congrArg L (Prod.ext (add_zero _).symm (zero_add _).symm)).trans (L.map_add p₁ p₂))
    have hL_fst : L p₁ = mfderiv I I Φv y dg := by
      have hs := hf_at.hasMFDerivAt.comp y
        ((hasMFDerivAt_id y).prodMk (hasMFDerivAt_const (c := v) (x := y)))
      rw [show Function.uncurry f ∘ (fun z : M ↦ (id z, v)) = ⇑Φv from funext fun z ↦
        (hφ v hv z).symm] at hs; exact (congrArg (fun T : E →L[ℝ] E ↦ T dg) hs.mfderiv).symm
    have hL_snd : L p₂ = mfderiv 𝓘(ℝ, V) I (fun t ↦ f y t) v (δ (Fin.last k)) :=
      (congrArg (fun T : V →L[ℝ] E ↦ T (δ (Fin.last k))) (hf_at.hasMFDerivAt.comp v
        ((hasMFDerivAt_const (c := y) (x := v)).prodMk (hasMFDerivAt_id v))).mfderiv).symm
    have hsymm_apply (w : TangentSpace I (f y v)) : (mfderiv I I Φk1.symm (f y v) w : E) =
        mfderiv I I Φk.symm y (tangentSpaceCast I (Φv.symm (f y v)) y
          (mfderiv I I Φv.symm (f y v) w)) := mfderiv_comp_apply_eq _ _ ((Φk.symm.mdifferentiable
      (by simp)) y) ((Φv.symm.mdifferentiable (by simp)) (f y v))
      (by rw [← hφ v hv y, Φv.symm_apply_apply]) w
    have hcancel : tangentSpaceCast I (Φv.symm (f y v)) y
        (mfderiv I I Φv.symm (f y v) (mfderiv I I Φv y dg)) = dg := by
      have hc := mfderiv_comp y ((Φv.symm.mdifferentiable (by simp)) (Φv y))
        ((Φv.mdifferentiable (by simp)) y)
      rw [show (⇑Φv.symm ∘ ⇑Φv) = id from funext Φv.symm_apply_apply, mfderiv_id] at hc
      change (mfderiv I I Φv.symm (f y v) _ : E) = dg; rw [← hφ v hv y]
      exact congrArg (fun T : E →L[ℝ] E ↦ T dg) hc.symm
    have hgen : tangentSpaceCast I (Φv.symm (f y v)) y (mfderiv I I Φv.symm (f y v)
        (mfderiv 𝓘(ℝ, V) I (fun t ↦ f y t) v (δ (Fin.last k)))) =
        forwardGen I O f φ hφ v hv y (δ (Fin.last k)) := by
      rw [forwardGen_eq_mfderiv]; exact (congrArg (fun T : V →L[ℝ] E ↦ T (δ (Fin.last k)))
        (mfderiv_comp v ((Φv.symm.mdifferentiable (by simp)) (f y v))
          (hf_at.comp v (mdifferentiableAt_const.prodMk mdifferentiableAt_id)))).symm
    have hih : tangentSpaceCast I (Φk.symm y) x (mfderiv I I Φk.symm y dg) =
        ∑ j : Fin k, adForwardVec I O f φ hφ (fun i : Fin (j.castSucc).1 ↦
          u (Fin.castLE (j.castSucc).isLt.le i)) (fun _ ↦ hu _)
          (u j.castSucc) (hu j.castSucc) x (δ j.castSucc) := ih u₀ hu₀ (Fin.init δ)
    change tangentSpaceCast I (Φk1.symm (f y v)) x (mfderiv I I Φk1.symm (f y v)
      (mfderiv 𝓘(ℝ, Fin (k + 1) → V) I (fun w ↦ finTraj_smooth f (k + 1) x w) u δ)) = _
    rw [hcomp_w, map_add, map_add, Fin.sum_univ_castSucc, ← hih]; congr 1
    · exact (by rw [hsymm_apply, hL_fst, hcancel] :
        (mfderiv I I Φk1.symm (f y v) (L p₁) : E) = mfderiv I I Φk.symm y dg)
    · exact (by rw [hsymm_apply, hL_snd, hgen, adForwardVec_eq_mfderiv]; rfl :
        (mfderiv I I Φk1.symm (f y v) (L p₂) : E) = (adForwardVec I O f φ hφ
          (fun i : Fin (Fin.last k).1 ↦ u (Fin.castLE (Fin.last k).isLt.le i))
          (fun _ ↦ hu _) (u (Fin.last k)) (hu (Fin.last k)) x (δ (Fin.last k)) : E))
private noncomputable def colSpan (O : Set V) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (k : ℕ) (u : Fin k → V)
    (hu : ∀ i, u i ∈ O) (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ {v | ∃ (j : Fin k) (d : V),
    v = adForwardVec I O f φ hφ (fun i : Fin j.1 ↦ u (Fin.castLE j.isLt.le i))
      (fun _ ↦ hu _) (u j) (hu j) x d}
private theorem surjective_mfderiv_finTraj_iff_colSpan_eq_top
    (hO_open : IsOpen O)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (k : ℕ) (u : Fin k → V)
    (hu : ∀ i, u i ∈ O) (x : M) :
    Function.Surjective (mfderiv 𝓘(ℝ, Fin k → V) I (fun w ↦ finTraj_smooth f k x w) u) ↔
      colSpan I O f φ hφ k u hu x = ⊤ := by
  classical
  let Φ := finTrajDiffeo I O φ k u hu
  let e := ((Φ.symm.isLocalDiffeomorph (finTraj_smooth f k x u)).mfderivToContinuousLinearEquiv
    (by simp)).trans (tangentSpaceCast I (Φ.symm (finTraj_smooth f k x u)) x)
  have hrange : LinearMap.range ((e.toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, Fin k → V) I (fun w ↦ finTraj_smooth f k x w) u) :
      (Fin k → V) →L[ℝ] TangentSpace I x) : (Fin k → V) →ₗ[ℝ] TangentSpace I x) =
      colSpan I O f φ hφ k u hu x := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨δ, rfl⟩
      change tangentSpaceCast I (Φ.symm (finTraj_smooth f k x u)) x (mfderiv I I Φ.symm
        (finTraj_smooth f k x u) (mfderiv 𝓘(ℝ, Fin k → V) I _ u δ)) ∈ _
      rw [mfderiv_finTraj_smooth_apply I hO_open hf_smooth hφ k u hu x δ]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, δ j, rfl⟩
    · rintro _ ⟨j, d, rfl⟩; refine ⟨Pi.single j d, ?_⟩
      change tangentSpaceCast I (Φ.symm (finTraj_smooth f k x u)) x (mfderiv I I Φ.symm
        (finTraj_smooth f k x u) (mfderiv 𝓘(ℝ, Fin k → V) I _ u (Pi.single j d))) = _
      rw [mfderiv_finTraj_smooth_apply I hO_open hf_smooth hφ k u hu x (Pi.single j d),
        Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
      · intro i _ hij; rw [Pi.single_eq_of_ne hij, adForwardVec_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [← hrange, LinearMap.range_eq_top]
  exact (EquivLike.comp_surjective
    (mfderiv 𝓘(ℝ, Fin k → V) I (fun w ↦ finTraj_smooth f k x w) u) e).symm

end DiffHelpers
end GeneratorsAndDifferential

section JakubczykSontag

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {O : Set V} {f : M → V → M} {φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M}

private theorem adForwardVec_congr (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u)
    {k : ℕ} {w₁ w₂ : Fin k → V} (hw₁ : ∀ i, w₁ i ∈ O) (hw₂ : ∀ i, w₂ i ∈ O) (hw : w₁ = w₂)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ O) (hu₂ : u₂ ∈ O) (hu : u₁ = u₂) (x : M) (δ : V) :
    adForwardVec I O f φ hφ w₁ hw₁ u₁ hu₁ x δ = adForwardVec I O f φ hφ w₂ hw₂ u₂ hu₂ x δ := by
  subst hw; subst hu; rfl
private noncomputable def adPerturbMap (I : ModelWithCorners ℝ E H) (O : Set V) (f : M → V → M)
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (m : ℕ) (y : M) (δ : V) (q : ((Fin m → V) × V) × ℝ) : E :=
  extChartAt I y (finTraj_smooth (revF O φ) m
    (revF O φ (f (finTraj_smooth f m y q.1.1) (q.1.2 + q.2 • δ)) q.1.2)
    (fun i ↦ q.1.1 (Fin.rev i)))
private theorem adForwardVec_continuousAt [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [FiniteDimensional ℝ V] (hO_open : IsOpen O)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (m : ℕ) (y : M) (δ : V) (w₀ : Fin m → V)
    (hw₀ : ∀ i, w₀ i ∈ O) (u₀ : V) (hu₀ : u₀ ∈ O) :
    ContinuousAt (fun p : (Fin m → V) × V ↦
      fderiv ℝ (fun t ↦ adPerturbMap I O f φ m y δ (p, t)) 0 1) (w₀, u₀) ∧
    ∀ (w : Fin m → V) (hw : ∀ i, w i ∈ O) (u : V) (hu : u ∈ O),
      fderiv ℝ (fun t ↦ adPerturbMap I O f φ m y δ ((w, u), t)) 0 1 =
        (adForwardVec I O f φ hφ w hw u hu y δ : E) := by
  let P := (Fin m → V) × V
  let Γ : P × ℝ → M := fun q ↦ finTraj_smooth (revF O φ) m
    (revF O φ (f (finTraj_smooth f m y q.1.1) (q.1.2 + q.2 • δ)) q.1.2)
    (fun i ↦ q.1.1 (Fin.rev i))
  have hrev_sm := contMDiffOn_uncurry_revF I hO_open f hf_smooth φ hφ
  have hOm : IsOpen (Set.univ ×ˢ (Set.univ.pi fun _ : Fin m ↦ O) : Set (M × (Fin m → V))) :=
    isOpen_univ.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ hO_open)
  have hO1 : IsOpen (Set.univ ×ˢ O : Set (M × V)) := isOpen_univ.prod hO_open
  have hΓ_md (w : Fin m → V) (hw : ∀ i, w i ∈ O) (u : V) (hu : u ∈ O) :
      ContMDiffAt 𝓘(ℝ, P × ℝ) I ∞ Γ ((w, u), 0) := by
    have hq11 : ContMDiff 𝓘(ℝ, P × ℝ) 𝓘(ℝ, Fin m → V) ∞ (fun q : P × ℝ ↦ q.1.1) :=
      (contDiff_fst.comp contDiff_fst).contMDiff
    have hq12 : ContMDiff 𝓘(ℝ, P × ℝ) 𝓘(ℝ, V) ∞ (fun q : P × ℝ ↦ q.1.2) :=
      (contDiff_snd.comp contDiff_fst).contMDiff
    have hsh : ContMDiff 𝓘(ℝ, P × ℝ) 𝓘(ℝ, V) ∞ (fun q : P × ℝ ↦ q.1.2 + q.2 • δ) :=
      ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)).contMDiff
    have htr := ((contMDiffOn_finTraj_smooth I O f hf_smooth m).contMDiffAt (x := (y, w))
      (hOm.mem_nhds ⟨trivial, fun i _ ↦ hw i⟩)).comp ((w, u), 0)
      (contMDiffAt_const.prodMk hq11.contMDiffAt)
    have hst := (hf_smooth.contMDiffAt (hO1.mem_nhds ⟨trivial, by simpa using hu⟩)).comp
      ((w, u), 0) (htr.prodMk hsh.contMDiffAt)
    have hrv1 := (hrev_sm.contMDiffAt (hO1.mem_nhds ⟨trivial, hu⟩)).comp ((w, u), 0)
      (hst.prodMk hq12.contMDiffAt)
    exact ((contMDiffOn_finTraj_smooth I O (revF O φ) hrev_sm m).contMDiffAt (hOm.mem_nhds
      ⟨trivial, fun i _ ↦ hw (Fin.rev i)⟩)).comp ((w, u), 0) (hrv1.prodMk (((ContinuousLinearMap.pi
      fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Fin.rev i)).contMDiff.comp hq11).contMDiffAt))
  have hΓ_zero (w : Fin m → V) (hw : ∀ i, w i ∈ O) (u : V) (hu : u ∈ O) : Γ ((w, u), 0) = y := by
    simp only [Γ, zero_smul, add_zero, revF_of_mem φ hu]
    rw [← finTrajDiffeo_symm_eq_finTraj_smooth_rev I O φ m w hw, ← hφ u hu,
      (φ u hu).symm_apply_apply, ← finTrajDiffeo_apply I O f φ hφ m w hw y,
      (finTrajDiffeo I O φ m w hw).symm_apply_apply]
  refine ⟨?_, fun w hw u hu ↦ ?_⟩
  · have hG_cd : ContDiffAt ℝ ∞ (adPerturbMap I O f φ m y δ) ((w₀, u₀), 0) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_extChartAt.contMDiffAt (x := Γ ((w₀, u₀), 0))
        ((chartAt H y).open_source.mem_nhds (by
          rw [hΓ_zero w₀ hw₀ u₀ hu₀]; exact mem_chart_source H y))).comp _ (hΓ_md w₀ hw₀ u₀ hu₀))
    exact (ContinuousAt.comp (f := fun p : P ↦ (p, (0 : ℝ))) ((hG_cd.fderiv_slice (m := 0)
      (by simp)).continuousAt) (continuousAt_id.prodMk continuousAt_const)).clm_apply
      continuousAt_const
  · let z₁ := finTraj_smooth f m y w; let g : ℝ → M := fun t ↦ Γ ((w, u), t)
    have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) I g 0 := ((hΓ_md w hw u hu).comp 0
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hmf_eq : fderiv ℝ (fun t ↦ adPerturbMap I O f φ m y δ ((w, u), t)) 0 1 =
        (mfderiv 𝓘(ℝ, ℝ) I g 0 (1 : ℝ) : E) :=
      (hg_md.mfderiv_eq_fderiv_extChartAt_conj (hΓ_zero w hw u hu)).symm ▸ rfl
    let h₁ : ℝ → V := fun t ↦ u + t • δ; let h₂ : V → M := fun v ↦ (φ u hu).symm (f z₁ v)
    have hg_comp : g = ⇑(finTrajDiffeo I O φ m w hw).symm ∘ h₂ ∘ h₁ := funext fun t ↦ by
      dsimp only [g, Γ, Function.comp_apply, z₁, h₁, h₂]
      rw [revF_of_mem φ hu, finTrajDiffeo_symm_eq_finTraj_smooth_rev I O φ m w hw]
    have hd : HasDerivAt h₁ δ 0 := by
      simpa only [h₁, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add u
    have hh₂ : MDifferentiableAt 𝓘(ℝ, V) I h₂ u := (((φ u hu).symm.contMDiff.contMDiffAt).comp u
      ((hf_smooth.contMDiffAt (hO1.mem_nhds ⟨trivial, hu⟩)).comp u
        (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
    have hh₂' : MDifferentiableAt 𝓘(ℝ, V) I h₂ (h₁ 0) := by simpa [h₁] using hh₂
    rw [hmf_eq, hg_comp, mfderiv_comp_apply_eq _ (h₂ ∘ h₁) (((finTrajDiffeo I O φ m w
      hw).symm.mdifferentiable (by simp)) z₁) (hh₂'.comp 0 hd.differentiableAt.mdifferentiableAt)
      (by simp [h₁, h₂, ← hφ u hu z₁]) (1 : ℝ), adForwardVec_eq_mfderiv, forwardGen_eq_mfderiv]
    congr 1; change (mfderiv 𝓘(ℝ, ℝ) I (h₂ ∘ h₁) 0 (1 : ℝ) : E) = _
    rw [mfderiv_comp_apply_eq h₂ h₁ hh₂ hd.differentiableAt.mdifferentiableAt
      (by simp [h₁]) (1 : ℝ)]
    congr 1; change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) h₁ 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm 1)
      : V) = δ
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]; simp; rfl

end Helpers

/-- **Jakubczyk–Sontag forward accessibility criterion (`main.tex:841-844`)**: a smooth
discrete-time diffeomorphism-valued system on `M` with compact convex control neighborhood
`U ∈ 𝓝 0` is forward accessible if and only if `dim Γ^+(x) = dim M` for all `x ∈ M`. -/
theorem jakubczykSontag_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U O : Set V} (hO_open : IsOpen O) (hU_sub : U ⊆ O) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) :
    (smoothControlSystem hU_sub hU_nhds f φ hφ).IsForwardAccessible ↔
      ∀ x : M, Module.finrank ℝ (gammaPlusSpan I U O hU_sub f φ hφ x) = Module.finrank ℝ E := by
  let sys := smoothControlSystem hU_sub hU_nhds f φ hφ
  rw [DiscreteControlSystem.isForwardAccessible_def]; constructor
  · intro hacc x
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have : BaireSpace M := BaireSpace.of_t2Space_locallyCompactSpace
    have : BaireSpace (interior (sys.reachable x)) := isOpen_interior.baireSpace
    have : Nonempty (interior (sys.reachable x)) := (hacc x).to_subtype
    let A : ℕ → Set M := fun k ↦
      (fun w : Fin (k + 1) → V ↦ finTraj_smooth f (k + 1) x w) '' (Set.univ.pi fun _ ↦ U)
    have hA_closed (k : ℕ) : IsClosed (A k) := ((isCompact_univ_pi fun _ ↦
      hU_comp).image_of_continuousOn ((contMDiffOn_finTraj_smooth I O f hf_smooth
      (k + 1)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hw ↦
      ⟨trivial, fun i _ ↦ hU_sub (hw i trivial)⟩)).isClosed
    have hUnion : (⋃ k : ℕ, ((↑) ⁻¹' A k : Set (interior (sys.reachable x)))) = Set.univ := by
      ext ⟨y, hy⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hy' := interior_subset hy
      simp only [DiscreteControlSystem.mem_reachable_iff,
        DiscreteControlSystem.mem_reachableAt_iff] at hy'
      obtain ⟨k, hk1, uSeq, rfl⟩ := hy'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
      exact ⟨m, fun i ↦ (uSeq i.1).1, fun i _ ↦ (uSeq i.1).2, (smoothControlSystem_finTraj hU_sub
        hU_nhds f φ hφ _ _ _).symm.trans (sys.finTraj_eq_traj (m + 1) x _ uSeq fun _ ↦ rfl)⟩
    obtain ⟨k, ⟨⟨y, hyS⟩, hy_int⟩⟩ := nonempty_interior_of_iUnion_of_closed
      (fun k ↦ (hA_closed k).preimage continuous_subtype_val) hUnion
    have hAk_int : (interior (A k)).Nonempty := ⟨y, mem_interior.mpr ⟨(↑) '' interior
      (((↑) ⁻¹' A k : Set (interior (sys.reachable x)))), fun _ ⟨_, hw, hzw⟩ ↦ hzw ▸
      Set.mem_preimage.mp (interior_subset hw), isOpen_interior.isOpenMap_subtype_val _
      isOpen_interior, ⟨⟨y, hyS⟩, hy_int, rfl⟩⟩⟩
    borelize E
    obtain ⟨u, huU, hreg_u⟩ : ∃ u ∈ (Set.univ.pi fun _ : Fin (k + 1) ↦ U), TauCeti.IsRegularPoint
        𝓘(ℝ, Fin (k + 1) → V) I (fun w ↦ finTraj_smooth f (k + 1) x w) u := by
      by_contra hno; push Not at hno
      have hnull : TauCeti.IsNullSet I (A k) :=
        TauCeti.isNullSet_image_of_not_isRegularPoint_of_contMDiffAt (WithTop.coe_le_coe.mpr le_top)
          (fun w hw ↦ contMDiffAt_finTraj_eval I hO_open hf_smooth (k + 1) x w fun i ↦
            hU_sub (hw i trivial)) hno
      rw [hnull.interior_eq_empty] at hAk_int; exact hAk_int.ne_empty rfl
    have hcol := (surjective_mfderiv_finTraj_iff_colSpan_eq_top I hO_open hf_smooth hφ (k + 1) u
      (fun i ↦ hU_sub (huU i trivial)) x).mp (TauCeti.isRegularPoint_iff.mp hreg_u)
    have hle : colSpan I O f φ hφ (k + 1) u (fun i ↦ hU_sub (huU i trivial)) x ≤
        gammaPlusSpan I U O hU_sub f φ hφ x := by
      rw [colSpan, Submodule.span_le]; rintro _ ⟨j, d, rfl⟩
      exact Submodule.subset_span ⟨j.1, fun i ↦ ⟨u (Fin.castLE j.isLt.le i), huU _ trivial⟩,
        ⟨u j, huU j trivial⟩, d, rfl⟩
    rw [eq_top_iff.mpr (hcol.symm.trans_le hle), finrank_top]; exact TauCeti.finrank_tangentSpace x
  · intro hdim x
    have hrank : ∀ r ≤ Module.finrank ℝ E, ∃ (k : ℕ) (_ : 1 ≤ k) (u : Fin k → V)
        (hu : ∀ i, u i ∈ interior U), r ≤ Module.finrank ℝ (colSpan I O f φ hφ k u
          (fun i ↦ hU_sub (interior_subset (hu i))) x) := by
      intro r hr; induction r with
      | zero => exact ⟨1, le_rfl, 0, fun _ ↦ mem_interior_iff_mem_nhds.mpr hU_nhds, Nat.zero_le _⟩
      | succ r ih =>
        obtain ⟨k, hk1, u, hu_int, hr_le⟩ := ih (Nat.le_of_succ_le hr)
        let huO : ∀ i, u i ∈ O := fun i ↦ hU_sub (interior_subset (hu_int i))
        let Wx := colSpan I O f φ hφ k u huO x
        by_cases htop : Wx = ⊤
        · refine ⟨k, hk1, u, hu_int, ?_⟩
          change r + 1 ≤ Module.finrank ℝ Wx
          rw [htop, finrank_top, TauCeti.finrank_tangentSpace]; exact hr
        · let y := finTraj_smooth f k x u; let Φ := finTrajDiffeo I O φ k u huO
          let T := ((Φ.symm.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv
            (by simp)).trans (tangentSpaceCast I (Φ.symm y) x)
          let Wy : Submodule ℝ (TangentSpace I y) := Wx.comap T.toLinearMap
          let WyE : Submodule ℝ E :=
            { carrier := {v : E | (v : TangentSpace I y) ∈ Wy}, add_mem' := Wy.add_mem,
              zero_mem' := Wy.zero_mem, smul_mem' := fun c _ ↦ Wy.smul_mem c }
          have hWy_ne : Wy ≠ ⊤ := fun hWy ↦ htop (eq_top_iff.mpr fun v _ ↦ by
            simpa [Wy] using (hWy ▸ Submodule.mem_top : T.symm v ∈ Wy))
          have hnot_le : ¬ (gammaPlusSpan I U O hU_sub f φ hφ y ≤ Wy) := fun hle ↦ hWy_ne
            (eq_top_iff.mpr ((Submodule.eq_top_of_finrank_eq
              ((hdim y).trans (TauCeti.finrank_tangentSpace y).symm)).symm.trans_le hle))
          rw [gammaPlusSpan, Submodule.span_le, Set.not_subset] at hnot_le
          obtain ⟨_, ⟨m, w₀, u₀, δ, rfl⟩, hv_not⟩ := hnot_le
          let w₀V : Fin m → V := fun i ↦ (w₀ i).1
          have hw₀O : ∀ i, w₀V i ∈ O := fun i ↦ hU_sub (w₀ i).2
          have hu₀O : u₀.1 ∈ O := hU_sub u₀.2
          obtain ⟨hcont, hval⟩ := adForwardVec_continuousAt hO_open hf_smooth hφ m y δ w₀V hw₀O
            u₀.1 hu₀O
          let φd : (Fin m → V) × V → E :=
            fun p ↦ fderiv ℝ (fun t ↦ adPerturbMap I O f φ m y δ (p, t)) 0 1
          have hnhds : ((Set.univ.pi fun _ : Fin m ↦ O) ×ˢ O) ∩ φd ⁻¹' (WyE : Set E)ᶜ ∈
              𝓝 (w₀V, u₀.1) := Filter.inter_mem (IsOpen.mem_nhds ((isOpen_set_pi Set.finite_univ
            fun _ _ ↦ hO_open).prod hO_open) ⟨fun _ _ ↦ hw₀O _, hu₀O⟩)
            (hcont.preimage_mem_nhds (WyE.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds (by
              change φd (w₀V, u₀.1) ∈ (WyE : Set E)ᶜ; rw [Set.mem_compl_iff, SetLike.mem_coe]
              dsimp only [φd]; rw [hval w₀V hw₀O u₀.1 hu₀O]; exact hv_not)))
          have htend : Tendsto (fun N : ℕ ↦ ((1 - 1 / ((N : ℝ) + 1)) • w₀V,
              (1 - 1 / ((N : ℝ) + 1)) • u₀.1)) atTop (𝓝 (w₀V, u₀.1)) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const (w₀V, u₀.1)
          obtain ⟨N, hN⟩ := (htend.eventually hnhds).exists
          let t : ℝ := 1 / ((N : ℝ) + 1); let w' := (1 - t) • w₀V; let v₀' := (1 - t) • u₀.1
          have ht_pos : 0 < t := by positivity
          have ha_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
          have hmem_int (z) (hz : z ∈ U) : (1 - t) • z ∈ interior U := by
            simpa using hU_conv.combo_closure_interior_mem_interior (subset_closure hz)
              (mem_interior_iff_mem_nhds.mpr hU_nhds) ha_nn ht_pos (sub_add_cancel 1 t)
          have hw'O : ∀ i, w' i ∈ O := fun i ↦ hN.1.1 i trivial; have hv₀'O : v₀' ∈ O := hN.1.2
          let u'' := Fin.append u (Fin.snoc w' v₀')
          have hu''_int : ∀ i, u'' i ∈ interior U := Fin.addCases
            (fun a ↦ by simp [u'', hu_int a]) (Fin.lastCases
              (by dsimp only [u'']; rw [Fin.append_right, Fin.snoc_last]; exact hmem_int _ u₀.2)
              (fun c ↦ by dsimp only [u'']; rw [Fin.append_right, Fin.snoc_castSucc]
                          exact hmem_int _ (w₀ c).2))
          have huwO : ∀ i, Fin.append u w' i ∈ O :=
            Fin.addCases (fun a ↦ by simp [huO]) (fun b ↦ by simp [hw'O])
          let hu''O : ∀ i, u'' i ∈ O := fun i ↦ hU_sub (interior_subset (hu''_int i))
          have hle : Wx ≤ colSpan I O f φ hφ (k + (m + 1)) u'' hu''O x := by
            dsimp only [Wx]; rw [colSpan, colSpan, Submodule.span_le]; rintro _ ⟨j, d, rfl⟩
            exact Submodule.subset_span ⟨Fin.castAdd (m + 1) j, d, adForwardVec_congr hφ _ _ (by
              ext i; exact (Fin.append_left u (Fin.snoc w' v₀') (Fin.castLE j.isLt.le i)).symm)
              _ _ (Fin.append_left u (Fin.snoc w' v₀') j).symm x d⟩
          have hmem_new : adForwardVec I O f φ hφ (Fin.append u w') huwO v₀' hv₀'O x δ ∈
              colSpan I O f φ hφ (k + (m + 1)) u'' hu''O x := Submodule.subset_span
            ⟨Fin.last (k + m), δ, adForwardVec_congr hφ huwO _ (funext <| Fin.addCases
              (fun a ↦ by rw [Fin.append_left]; exact (Fin.append_left u (Fin.snoc w' v₀') a).symm)
              (fun b ↦ by dsimp only [u'']; rw [Fin.append_right, show Fin.castLE (k + m).le_succ
                (Fin.natAdd k b) = Fin.natAdd k b.castSucc from rfl,
                Fin.append_right, Fin.snoc_castSucc])) hv₀'O _
              (by dsimp only [u'']; rw [show Fin.last (k + m) = Fin.natAdd k (Fin.last m) from by
                ext; simp, Fin.append_right, Fin.snoc_last]) x δ⟩
          have hT_not : adForwardVec I O f φ hφ (Fin.append u w') huwO v₀' hv₀'O x δ ∉ Wx := by
            intro hin; have hmem' : φd (w', v₀') ∈ (WyE : Set E)ᶜ := hN.2; dsimp only [φd] at hmem'
            rw [Set.mem_compl_iff, SetLike.mem_coe, hval w' hw'O v₀' hv₀'O] at hmem'
            apply hmem'; change T (adForwardVec I O f φ hφ w' hw'O v₀' hv₀'O y δ) ∈ Wx
            let Φm := finTrajDiffeo I O φ m w' hw'O
            have hΦ : (finTrajDiffeo I O φ (k + m) (Fin.append u w') huwO).symm =
                Φm.symm.trans Φ.symm := by rw [show finTrajDiffeo I O φ (k + m) (Fin.append u w')
              huwO = Φ.trans Φm by ext p; simp [Φ, Φm, finTrajDiffeo_apply I O f φ hφ,
              finTraj_smooth_append], Diffeomorph.symm_trans']
            have happ : (adForwardVec I O f φ hφ (Fin.append u w') huwO v₀' hv₀'O x δ : E) =
                mfderiv I I Φ.symm y (adForwardVec I O f φ hφ w' hw'O v₀' hv₀'O y δ) := by
              rw [adForwardVec_eq_mfderiv, hΦ, finTraj_smooth_append f k m x u w']
              change (mfderiv I I (Φ.symm ∘ Φm.symm) (finTraj_smooth f m y w')
                (forwardGen I O f φ hφ v₀' hv₀'O _ δ) : E) = _
              rw [mfderiv_comp_apply_eq Φ.symm Φm.symm ((Φ.symm.mdifferentiable (by simp)) y)
                ((Φm.symm.mdifferentiable (by simp)) _) (by rw [← finTrajDiffeo_apply I O f φ hφ
                  m w' hw'O y, Φm.symm_apply_apply])]
              congr 1; exact (adForwardVec_eq_mfderiv I hφ w' hw'O v₀' hv₀'O y δ).symm
            exact happ.symm ▸ hin
          exact ⟨k + (m + 1), by omega, u'', hu''_int, Nat.succ_le_of_lt (lt_of_le_of_lt hr_le
            (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun heq ↦
              hT_not (by dsimp only [Wx]; rw [heq]; exact hmem_new))))⟩
    obtain ⟨k, hk1, u, hu_int, hfin⟩ := hrank (Module.finrank ℝ E) le_rfl
    have hsurj := (surjective_mfderiv_finTraj_iff_colSpan_eq_top I hO_open hf_smooth hφ k u
      (fun i ↦ hU_sub (interior_subset (hu_int i))) x).mpr (Submodule.eq_top_of_finrank_eq
      (le_antisymm ((Submodule.finrank_le _).trans (TauCeti.finrank_tangentSpace x).le) hfin))
    have htraj_eq : (fun v ↦ sys.finTraj k x v) = fun v ↦ finTraj_smooth f k x v :=
      funext fun v ↦ smoothControlSystem_finTraj hU_sub hU_nhds f φ hφ k x v
    have hW_open : IsOpen (Set.univ.pi fun _ : Fin k ↦ interior U) :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior
    have hdiff : ContMDiffOn 𝓘(ℝ, Fin k → V) I 1 (fun v ↦ sys.finTraj k x v)
        (Set.univ.pi fun _ ↦ interior U) := htraj_eq ▸ (((contMDiffOn_finTraj_smooth I O f
      hf_smooth k).comp ((contMDiffOn_const (c := x)).prodMk contMDiffOn_id) fun _ hv ↦
      ⟨trivial, hv⟩).mono (Set.pi_mono fun _ _ ↦ interior_subset.trans hU_sub)).of_le
      (WithTop.coe_le_coe.mpr le_top)
    have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin k → V) I (fun v ↦ sys.finTraj k x v) u :=
      TauCeti.isRegularPoint_iff.mpr (htraj_eq ▸ hsurj)
    obtain ⟨t, ht_open, hyt, s, hs_eq, hs_md, hfs⟩ := hreg.exists_contMDiffOn_section hdiff
      hW_open (fun i _ ↦ hu_int i) le_rfl
    refine ⟨sys.finTraj k x u, mem_interior.mpr ⟨t ∩ s ⁻¹' (Set.univ.pi fun _ ↦ interior U),
      fun z hz ↦ ?_, hs_md.continuousOn.isOpen_inter_preimage ht_open hW_open,
      ⟨hyt, by rw [Set.mem_preimage, hs_eq]; exact fun i _ ↦ hu_int i⟩⟩⟩
    let uSeq : ControlSeq U := fun j ↦ if hj : j < k then
      ⟨s z ⟨j, hj⟩, interior_subset (hz.2 ⟨j, hj⟩ trivial)⟩ else ⟨0, mem_of_mem_nhds hU_nhds⟩
    exact (DiscreteControlSystem.mem_reachable_iff sys).mpr ⟨k, hk1,
      (DiscreteControlSystem.mem_reachableAt_iff sys).mpr ⟨uSeq,
        (sys.finTraj_eq_traj k x (s z) uSeq fun i ↦ by simp [uSeq, i.isLt]).symm.trans
          (hfs z hz.1)⟩⟩
private theorem revControlSystem_reachable_eq_controllable {E H M V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace V] [Zero V] {U O : Set V} (hU_sub : U ⊆ O)
    (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M) (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M)
    (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) (x : M) :
    (smoothControlSystem hU_sub hU_nhds (revF O φ) (φ_rev O φ) (hφ_rev O φ)).reachable x =
      (smoothControlSystem hU_sub hU_nhds f φ hφ).controllable x := by
  let sys := smoothControlSystem hU_sub hU_nhds f φ hφ
  let revSys := smoothControlSystem hU_sub hU_nhds (revF O φ) (φ_rev O φ) (hφ_rev O φ)
  let revSeq (k : ℕ) (uSeq : ControlSeq U) : ControlSeq U := fun j ↦
    if hj : j < k then uSeq (k - 1 - j) else ⟨0, mem_of_mem_nhds hU_nhds⟩
  have hrev (k : ℕ) (uSeq : ControlSeq U) (i : Fin k) : (revSeq k uSeq i.1).1 =
      (uSeq (Fin.rev i).1).1 := by
    simp only [revSeq, i.isLt, ↓reduceDIte]; congr 2; dsimp [Fin.rev]; omega
  ext y; simp only [DiscreteControlSystem.mem_reachable_iff,
    DiscreteControlSystem.mem_reachableAt_iff, DiscreteControlSystem.mem_controllable_iff,
    DiscreteControlSystem.mem_controllableAt_iff]; constructor
  · rintro ⟨k, hk1, uSeq, rfl⟩; let w : Fin k → V := fun i ↦ (uSeq (Fin.rev i).1).1
    have hwO : ∀ i, w i ∈ O := fun i ↦ hU_sub (uSeq (Fin.rev i).1).2
    refine ⟨k, hk1, revSeq k uSeq, ?_⟩
    rw [← sys.finTraj_eq_traj k _ w (revSeq k uSeq) (hrev k uSeq), smoothControlSystem_finTraj,
      ← finTrajDiffeo_apply I O f φ hφ k w hwO, ← revSys.finTraj_eq_traj k x
      (fun i ↦ w (Fin.rev i)) uSeq fun i ↦ by dsimp only [w]; rw [Fin.rev_rev],
      smoothControlSystem_finTraj, ← finTrajDiffeo_symm_eq_finTraj_smooth_rev I O φ k w hwO x]
    exact (finTrajDiffeo I O φ k w hwO).apply_symm_apply x
  · rintro ⟨k, hk1, uSeq, hx⟩; let w : Fin k → V := fun i ↦ (uSeq i.1).1
    have hwO : ∀ i, w i ∈ O := fun i ↦ hU_sub (uSeq _).2; refine ⟨k, hk1, revSeq k uSeq, ?_⟩
    rw [← revSys.finTraj_eq_traj k x (fun i ↦ w (Fin.rev i)) (revSeq k uSeq) (hrev k uSeq),
      smoothControlSystem_finTraj, ← finTrajDiffeo_symm_eq_finTraj_smooth_rev I O φ k w hwO x,
      ← hx, ← sys.finTraj_eq_traj k y w uSeq fun _ ↦ rfl, smoothControlSystem_finTraj,
      ← finTrajDiffeo_apply I O f φ hφ k w hwO y]
    exact (finTrajDiffeo I O φ k w hwO).symm_apply_apply y

/-- **Jakubczyk–Sontag backward accessibility criterion (`main.tex:845-848`)**: a smooth
discrete-time diffeomorphism-valued system on `M` with compact convex control neighborhood
`U ∈ 𝓝 0` is backward accessible if and only if `dim Γ^-(x) = dim M` for all `x ∈ M`. -/
theorem jakubczykSontag_backward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U O : Set V} (hO_open : IsOpen O) (hU_sub : U ⊆ O) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) :
    (smoothControlSystem hU_sub hU_nhds f φ hφ).IsBackwardAccessible ↔
      ∀ x : M, Module.finrank ℝ (gammaMinusSpan I U O hU_sub φ x) = Module.finrank ℝ E := by
  have hrev_acc : (smoothControlSystem hU_sub hU_nhds f φ hφ).IsBackwardAccessible ↔
      (smoothControlSystem hU_sub hU_nhds (revF O φ) (φ_rev O φ)
        (hφ_rev O φ)).IsForwardAccessible := by
    rw [DiscreteControlSystem.isBackwardAccessible_def,
      DiscreteControlSystem.isForwardAccessible_def]
    exact forall_congr' fun x ↦ by rw [revControlSystem_reachable_eq_controllable]
  have hspan (x : M) : gammaPlusSpan I U O hU_sub (revF O φ) (φ_rev O φ) (hφ_rev O φ) x =
      gammaMinusSpan I U O hU_sub φ x := by
    refine congrArg (Submodule.span ℝ) (Set.ext fun v ↦ exists_congr fun k ↦
      exists_congr fun w ↦ exists_congr fun u₀ ↦ exists_congr fun δ ↦ ?_)
    exact iff_of_eq (congrArg (v = ·) (adForwardVec_rev_eq_adBackwardVec I hO_open φ
      (fun i ↦ (w i).1) (fun i ↦ hU_sub (w i).2) u₀.1 (hU_sub u₀.2) x δ))
  rw [hrev_acc, jakubczykSontag_forward I hO_open hU_sub hU_comp hU_conv hU_nhds (revF O φ)
    (contMDiffOn_uncurry_revF I hO_open f hf_smooth φ hφ) (φ_rev O φ) (hφ_rev O φ)]
  exact forall_congr' fun x ↦ by rw [hspan x]

/-- **Jakubczyk–Sontag accessibility criterion (`main.tex:849`)**: a smooth discrete-time
diffeomorphism-valued system on `M` with compact convex control neighborhood `U ∈ 𝓝 0` is
accessible if and only if `dim Γ^+(x) = dim M` and `dim Γ^-(x) = dim M` for all `x ∈ M`. -/
theorem jakubczykSontag_accessible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U O : Set V} (hO_open : IsOpen O) (hU_sub : U ⊆ O) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : V)) (f : M → V → M)
    (hf_smooth : ContMDiffOn (I.prod 𝓘(ℝ, V)) I ∞ (Function.uncurry f) (Set.univ ×ˢ O))
    (φ : ∀ u ∈ O, M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ u (hu : u ∈ O) (x : M), φ u hu x = f x u) :
    (smoothControlSystem hU_sub hU_nhds f φ hφ).IsAccessible ↔
      (∀ x : M, Module.finrank ℝ (gammaPlusSpan I U O hU_sub f φ hφ x) = Module.finrank ℝ E) ∧
      (∀ x : M, Module.finrank ℝ (gammaMinusSpan I U O hU_sub φ x) = Module.finrank ℝ E) := by
  rw [DiscreteControlSystem.isAccessible_def]
  exact (jakubczykSontag_forward I hO_open hU_sub hU_comp hU_conv hU_nhds f hf_smooth φ hφ).and
    (jakubczykSontag_backward I hO_open hU_sub hU_comp hU_conv hU_nhds f hf_smooth φ hφ)

end JakubczykSontag

section NonVacuity

/-- Joint non-vacuity witness for the Jakubczyk–Sontag theorem (`main.tex:839-851`): the
translation system `x_{k+1} = x_k + u_k` on `M = ℝ` with `V = ℝ`, `U = [-1, 1]`, and `O = univ`
satisfies all hypotheses jointly and is accessible. -/
theorem example_jakubczykSontag :
    let f : ℝ → ℝ → ℝ := fun x u ↦ x + u
    let U : Set ℝ := Set.Icc (-1 : ℝ) 1
    let O : Set ℝ := Set.univ
    let φ : ∀ u ∈ O, ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := fun u _ ↦
      { toFun := fun x ↦ x + u, invFun := fun x ↦ x - u
        left_inv := fun x ↦ add_sub_cancel_right x u, right_inv := fun x ↦ sub_add_cancel x u
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
    let hφ : ∀ u (hu : u ∈ O) (x : ℝ), φ u hu x = f x u := fun _ _ _ ↦ rfl
    let hU_sub : U ⊆ O := Set.subset_univ _
    let hU_nhds : U ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    (smoothControlSystem hU_sub hU_nhds f φ hφ).IsAccessible := by
  intro f U O φ hφ hU_sub hU_nhds
  have hf_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Set.univ ×ˢ O) := (contMDiff_fst.add contMDiff_snd).contMDiffOn
  have hderiv1 (c : ℝ) (g h : ℝ → ℝ) (hg : HasDerivAt g c 0) (heq : h = g) :
      @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h 0 (1 : ℝ)) c := by
    rw [heq]; change @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm 1)) c
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]; simp; rfl
  have hrank1 (x : ℝ) (S : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ) x)) (v : TangentSpace 𝓘(ℝ, ℝ) x)
      (hv : v ∈ S) (hne : (v : ℝ) ≠ 0) : Module.finrank ℝ S = Module.finrank ℝ ℝ := by
    have hpos : 0 < Module.finrank ℝ S := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hv⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
    have := (Submodule.finrank_le S).trans (TauCeti.finrank_tangentSpace x).le
    rw [Module.finrank_self] at *; omega
  have h0O : (0 : ℝ) ∈ O := Set.mem_univ 0
  refine (jakubczykSontag_accessible 𝓘(ℝ, ℝ) isOpen_univ hU_sub isCompact_Icc (convex_Icc (-1) 1)
    hU_nhds f hf_smooth φ hφ).mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · refine hrank1 x _ (adForwardVec 𝓘(ℝ, ℝ) O f φ hφ Fin.elim0 (fun i ↦ i.elim0) 0 h0O x 1)
      (Submodule.subset_span ⟨0, Fin.elim0, ⟨0, mem_of_mem_nhds hU_nhds⟩, 1, rfl⟩) fun h0 ↦ ?_
    have h1 := congrArg (fun z : TangentSpace 𝓘(ℝ, ℝ) x ↦ (z : ℝ)) h0
    rw [adForwardVec_eq_mfderiv] at h1; change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id x
      (forwardGen 𝓘(ℝ, ℝ) O f φ hφ 0 h0O x 1) : ℝ) = 0 at h1
    rw [mfderiv_id, ContinuousLinearMap.id_apply, forwardGen_eq_mfderiv] at h1
    exact (by norm_num : (1 : ℝ) ≠ 0) ((hderiv1 1 (fun v ↦ x + v) _ ((hasDerivAt_id
      (0 : ℝ)).const_add x) (funext fun v ↦ sub_zero (x + v))).symm.trans h1)
  · refine hrank1 x _ (adBackwardVec 𝓘(ℝ, ℝ) O φ Fin.elim0 (fun i ↦ i.elim0) 0 h0O x 1)
      (Submodule.subset_span ⟨0, Fin.elim0, ⟨0, mem_of_mem_nhds hU_nhds⟩, 1, rfl⟩) fun h0 ↦ ?_
    have h1 := congrArg (fun z : TangentSpace 𝓘(ℝ, ℝ) x ↦ (z : ℝ)) h0
    rw [← adForwardVec_rev_eq_adBackwardVec 𝓘(ℝ, ℝ) isOpen_univ φ, adForwardVec_eq_mfderiv] at h1
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id x (forwardGen 𝓘(ℝ, ℝ) O (revF O φ) (φ_rev O φ)
      (hφ_rev O φ) 0 h0O x 1) : ℝ) = 0 at h1
    rw [mfderiv_id, ContinuousLinearMap.id_apply, forwardGen_eq_mfderiv] at h1
    exact (by norm_num : (-1 : ℝ) ≠ 0) ((hderiv1 (-1) (fun v ↦ x - v) _ ((hasDerivAt_id
      (0 : ℝ)).const_sub x) (funext fun v ↦ by
        simp only [φ_rev, revF_of_mem φ (Set.mem_univ v)]; exact add_zero _)).symm.trans h1)

end NonVacuity

end Papers.arxiv_2302_00145
