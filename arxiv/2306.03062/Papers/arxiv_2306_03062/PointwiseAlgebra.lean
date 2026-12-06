module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Contact.Paracontact
public import PaperLib.Geometry.Contact.ParacontactEigen
public import Papers.arxiv_2306_03062.Defs
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Pointwise Algebra, Smoothness, and Eigen-Splittings of Weak Para-`f`-Structures

Pointwise and smooth algebraic identities (Proposition 1.1), compatible metric from a
skew-symmetric representation (Remark 1.2), eigenspace splittings for positive-definite `Q`
(Remark 1.3), product-space endomorphisms (Remark 1.4), `TauCeti` paracontact bridges, and
smooth/differentiable section helpers for Vladimir Rovenski, *Geometry of a weak para-`f`-structure*
(`arXiv:2306.03062v1`).
-/

public section

open Bundle FiberBundle Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

/-! ### 1. Pointwise Weak Almost Para-`f`-Structures (`main.tex:137-149, 202-217, 350-367`) -/

namespace WeakAlmostParaFPointwise

section PointwiseAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p : ℕ}
  (S : WeakAlmostParaFPointwise V p)

/-- Proposition 1.1(a), part 1: `f ξ_i = 0`, proved from `f³ = f Q`, `f² = Q - ∑ η^j ⊗ ξ_j`,
and `η^j(ξ_i) = δ^j_i`. -/
@[simp, grind =] theorem f_ξ (i : Fin p) : S.f (S.ξ i) = 0 := by
  have h1 : S.f (S.f (S.ξ i)) = S.Q (S.ξ i) - S.ξ i := by
    rw [S.f_sq]; have hsum : (∑ j : Fin p, S.η j (S.ξ i) • S.ξ j) = S.ξ i := by simp [S.η_ξ]
    rw [hsum]
  have h2 := congrArg S.f h1
  rw [S.f_cube, map_sub] at h2
  exact sub_eq_self.mp h2.symm

/-- `Q ξ_i = ξ_i`. -/
@[simp, grind =] theorem Q_ξ (i : Fin p) : S.Q (S.ξ i) = S.ξ i :=
  S.Q_ker (S.ξ i) (S.f_ξ i)

/-- Proposition 1.1(a), part 3: `η^i ∘ Q = η^i`. -/
@[simp, grind =] theorem η_Q (i : Fin p) (u : V) : S.η i (S.Q u) = S.η i u := by
  have h := congrArg (S.η i) (S.f_sq u)
  rw [S.η_f i (S.f u), map_sub, map_sum] at h
  have hsum : (∑ j : Fin p, S.η i (S.η j u • S.ξ j)) = S.η i u := by simp [map_smul, S.η_ξ]
  rw [hsum] at h; linarith

/-- Proposition 1.1(a), part 4: `[Q, f] = 0`, i.e., `Q (f u) = f (Q u)`. -/
theorem Q_f_comm (u : V) : S.Q (S.f u) = S.f (S.Q u) := by
  have h2 : S.f (S.f (S.f u)) = S.Q (S.f u) := by
    rw [S.f_sq (S.f u)]
    have hsum : (∑ i : Fin p, S.η i (S.f u) • S.ξ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [S.η_f, zero_smul]
    rw [hsum, sub_zero]
  exact h2.symm.trans (S.f_cube u)

/-- Horizontal projection `u^⊤ = u - ∑ i, η^i(u) • ξ_i` onto `⋂_i ker η^i`. -/
def horizProj : V →ₗ[ℝ] V :=
  LinearMap.id - ∑ i : Fin p, (S.η i).smulRight (S.ξ i)

/-- Evaluation of `horizProj`. -/
@[grind =] theorem horizProj_apply (u : V) :
    S.horizProj u = u - ∑ i : Fin p, S.η i u • S.ξ i := by simp [horizProj]

/-- `η^i(u^⊤) = 0`. -/
@[simp, grind =] theorem η_horizProj (i : Fin p) (u : V) : S.η i (S.horizProj u) = 0 := by
  simp [horizProj_apply, map_sum, map_smul, S.η_ξ]

/-- `f(u^⊤) = f u`. -/
@[simp, grind =] theorem f_horizProj (u : V) : S.f (S.horizProj u) = S.f u := by
  simp [horizProj_apply, map_sub, map_sum, map_smul]

/-- `(f u)^⊤ = f u`. -/
@[simp, grind =] theorem horizProj_f (u : V) : S.horizProj (S.f u) = S.f u := by
  simp [horizProj_apply, S.η_f]

/-- `u^⊤ ∈ range f` for every `u : V`. -/
theorem horizProj_mem_range (u : V) : S.horizProj u ∈ LinearMap.range S.f := by
  let Qinv := (LinearEquiv.ofBijective S.Q S.Q_bijective).symm
  have hQinv : ∀ w, S.Q (Qinv w) = w := (LinearEquiv.ofBijective S.Q S.Q_bijective).apply_symm_apply
  have hη : ∀ i w, S.η i (Qinv w) = S.η i w := fun i w ↦ by rw [← S.η_Q i (Qinv w), hQinv]
  refine ⟨S.f (Qinv (S.horizProj u)), ?_⟩
  rw [S.f_sq, hQinv]
  have hsum : (∑ i : Fin p, S.η i (Qinv (S.horizProj u)) • S.ξ i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hη, S.η_horizProj, zero_smul]
  rw [hsum, sub_zero]

/-- Non-metric `ker f = span {ξ_i}` at the pointwise level. -/
theorem ker_f_eq_span_ξ :
    LinearMap.ker S.f = Submodule.span ℝ (Set.range S.ξ) := by
  apply le_antisymm
  · intro u hu
    have hfu : S.f u = 0 := LinearMap.mem_ker.mp hu
    have hQu : S.Q u = u := S.Q_ker u hfu
    have hffu : S.f (S.f u) = 0 := by rw [hfu, map_zero]
    nth_rw 1 [S.f_sq] at hffu
    rw [hQu] at hffu
    have hu_eq : u = ∑ i : Fin p, S.η i u • S.ξ i := sub_eq_zero.mp hffu
    rw [hu_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (S.f_ξ i)

/-- Non-metric `range f = ⋂_i ker η^i` (`main.tex:145`). -/
theorem range_f_eq_iInf_ker_η :
    LinearMap.range S.f = ⨅ i : Fin p, LinearMap.ker (S.η i) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr (S.η_f i u)
  · intro u hu
    have hhor : S.horizProj u = u := by
      rw [horizProj_apply]
      have hsum : (∑ i : Fin p, S.η i u • S.ξ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu i), zero_smul]
      rw [hsum, sub_zero]
    rw [← hhor]
    exact S.horizProj_mem_range u

/-- Non-metric eq. `\eqref{2.1-D}` (`main.tex:147`): `f u ∈ range f` for all `u`. -/
theorem f_mem_range (u : V) : S.f u ∈ LinearMap.range S.f := ⟨u, rfl⟩

/-- Non-metric `Q`-invariance of `range f` (`main.tex:149`). -/
theorem Q_mem_range {u : V} (hu : u ∈ LinearMap.range S.f) : S.Q u ∈ LinearMap.range S.f := by
  rw [S.range_f_eq_iInf_ker_η, Submodule.mem_iInf] at hu ⊢
  intro i
  rw [LinearMap.mem_ker, S.η_Q]
  exact LinearMap.mem_ker.mp (hu i)

/-- Non-metric Remark 1.3: complementary decomposition `V = range f ⊕ ker f`. -/
theorem isCompl_range_ker : IsCompl (LinearMap.range S.f) (LinearMap.ker S.f) := by
  refine ⟨Submodule.disjoint_def.mpr fun u hu1 hu2 ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ ?_)⟩
  · rw [S.range_f_eq_iInf_ker_η, Submodule.mem_iInf] at hu1
    have hfu : S.f u = 0 := LinearMap.mem_ker.mp hu2
    have hffu : S.f (S.f u) = 0 := by rw [hfu, map_zero]
    rw [S.f_sq, S.Q_ker u hfu] at hffu
    have hsum : (∑ i : Fin p, S.η i u • S.ξ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [LinearMap.mem_ker.mp (hu1 i), zero_smul]
    rw [hsum, sub_zero] at hffu
    exact hffu
  · rw [show u = S.horizProj u + ∑ i : Fin p, S.η i u • S.ξ i by simp [horizProj_apply]]
    refine Submodule.add_mem_sup (S.horizProj_mem_range u) ?_
    rw [S.ker_f_eq_span_ξ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Remark 1.4 (corrected `+` sign): product endomorphism `bar_f(u, a) = (f u + ∑ a^i ξ_i, η u)`. -/
def prodBarF : (V × (Fin p → ℝ)) →ₗ[ℝ] (V × (Fin p → ℝ)) where
  toFun v := (S.f v.1 + ∑ i : Fin p, v.2 i • S.ξ i, fun i ↦ S.η i v.1)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
        Finset.sum_add_distrib]; abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
  map_smul' c v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul, smul_add,
        Finset.smul_sum, smul_smul, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul,
        RingHom.id_apply]

/-- Evaluation of `prodBarF`. -/
@[simp, grind =] theorem prodBarF_apply (u : V) (a : Fin p → ℝ) :
    S.prodBarF (u, a) = (S.f u + ∑ i : Fin p, a i • S.ξ i, fun i ↦ S.η i u) := by
  rw [prodBarF]; rfl

/-- The product-space nonsingular endomorphism `bar_Q(u, a) = (Q u, a)` (Remark 1.4). -/
def prodBarQ : (V × (Fin p → ℝ)) →ₗ[ℝ] (V × (Fin p → ℝ)) where
  toFun v := (S.Q v.1, v.2)
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

/-- Evaluation of `prodBarQ`. -/
@[simp, grind =] theorem prodBarQ_apply (u : V) (a : Fin p → ℝ) :
    S.prodBarQ (u, a) = (S.Q u, a) := by
  rw [prodBarQ]; rfl

/-- Remark 1.4 (repaired): `bar_f² = +bar_Q` on `V × (Fin p → ℝ)`. -/
theorem prodBarF_sq_eq_prodBarQ (v : V × (Fin p → ℝ)) :
    S.prodBarF (S.prodBarF v) = S.prodBarQ v := by
  rcases v with ⟨u, a⟩
  ext
  · simp only [prodBarF_apply, prodBarQ_apply, map_add, map_sum, map_smul, S.f_ξ, smul_zero,
      Finset.sum_const_zero, add_zero, S.f_sq, sub_add_cancel]
  · rename_i i
    simp only [prodBarF_apply, prodBarQ_apply, map_add, map_sum, map_smul, S.η_f, zero_add,
      S.η_ξ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

/-- The uncorrected Remark 1.4 endomorphism with `- ∑ a^i ξ_i`, recorded in
`README.md` (`## Formalization Notes`). -/
def prodBarFPaper : (V × (Fin p → ℝ)) →ₗ[ℝ] (V × (Fin p → ℝ)) where
  toFun v := (S.f v.1 - ∑ i : Fin p, v.2 i • S.ξ i, fun i ↦ S.η i v.1)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
        Finset.sum_add_distrib]; abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
  map_smul' c v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul, smul_sub,
        Finset.smul_sum, smul_smul, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul,
        RingHom.id_apply]

/-- Evaluation of `prodBarFPaper`. -/
@[simp, grind =] theorem prodBarFPaper_apply (u : V) (a : Fin p → ℝ) :
    S.prodBarFPaper (u, a) = (S.f u - ∑ i : Fin p, a i • S.ξ i, fun i ↦ S.η i u) := by
  rw [prodBarFPaper]; rfl

end PointwiseAPI

/-- Canonical `TauCeti.ParacontactStructure` induced by a pointwise weak almost para-`f`-structure
of corank `1` when `Q = id`. -/
def toParacontactStructure {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : WeakAlmostParaFPointwise V 1) (hQ : ∀ u, S.Q u = u) :
    TauCeti.ParacontactStructure V where
  φ := S.f
  ξ := S.ξ 0
  η := S.η 0
  η_ξ := by simp [S.η_ξ]
  φ_apply_φ v := by simp [S.f_sq, hQ]

end WeakAlmostParaFPointwise

/-! ### 2. Smooth Non-Metric `WeakParaF` and `WeakAlmostParaF` (`main.tex:129-149, 202-208`) -/

namespace WeakParaF

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : WeakParaF I M)

/-- The `(1, 1)`-tensor `f` at `x : M` as an `ℝ`-linear map. -/
def f (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.fCLM x).toLinearMap
/-- The `(1, 1)`-tensor `Q` at `x : M` as an `ℝ`-linear map. -/
def Q (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.QCLM x).toLinearMap
/-- Unfolding lemma for `WeakParaF.f`. -/
theorem f_def (x : M) : S.f x = (S.fCLM x).toLinearMap := by rw [f]
/-- Unfolding lemma for `WeakParaF.Q`. -/
theorem Q_def (x : M) : S.Q x = (S.QCLM x).toLinearMap := by rw [Q]
/-- Evaluation of `WeakParaF.f`. -/
theorem f_apply (x : M) (u : TangentSpace I x) : S.f x u = S.fCLM x u := by rw [f_def]; rfl
/-- Evaluation of `WeakParaF.Q`. -/
theorem Q_apply (x : M) (u : TangentSpace I x) : S.Q x u = S.QCLM x u := by rw [Q_def]; rfl

end WeakParaF

namespace WeakAlmostParaF

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : WeakAlmostParaF I M p)

/-- The `(1, 1)`-tensor `f` at `x : M` as an `ℝ`-linear map. -/
def f (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := S.toWeakParaF.f x
/-- The `(1, 1)`-tensor `Q` at `x : M` as an `ℝ`-linear map. -/
def Q (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := S.toWeakParaF.Q x
/-- Evaluation of `WeakAlmostParaF.f`. -/
theorem f_apply (x : M) (u : TangentSpace I x) : S.f x u = S.fCLM x u := by
  rw [f, WeakParaF.f_apply]
/-- Evaluation of `WeakAlmostParaF.Q`. -/
theorem Q_apply (x : M) (u : TangentSpace I x) : S.Q x u = S.QCLM x u := by
  rw [Q, WeakParaF.Q_apply]

/-- Pointwise `WeakAlmostParaFPointwise` structure at `x : M`. -/
def toPointwise (x : M) : WeakAlmostParaFPointwise (TangentSpace I x) p where
  f := S.f x
  Q := S.Q x
  ξ i := S.ξ i x
  η i := S.η i x
  Q_bijective := by simpa [Q, WeakParaF.Q_def] using S.Q_bijective x
  f_cube u := by simpa [S.f_apply, S.Q_apply] using S.f_cube x u
  Q_ker u hu := by rw [S.Q_apply]; exact S.Q_ker x u ((S.f_apply x u).symm.trans hu)
  f_sq u := by simpa [S.f_apply, S.Q_apply] using S.f_sq x u
  η_ξ := S.η_ξ x
  η_f i u := by simpa [S.f_apply] using S.η_f x i u

/-- Smooth non-metric Proposition 1.1(a): `f ξ_i = 0`. -/
@[simp, grind =] theorem f_ξ (x : M) (i : Fin p) : S.f x (S.ξ i x) = 0 :=
  (S.toPointwise x).f_ξ i
/-- Smooth non-metric Proposition 1.1(a): `Q ξ_i = ξ_i`. -/
@[simp, grind =] theorem Q_ξ (x : M) (i : Fin p) : S.Q x (S.ξ i x) = S.ξ i x :=
  (S.toPointwise x).Q_ξ i
/-- Smooth non-metric Proposition 1.1(a): `η^i ∘ Q = η^i`. -/
@[simp, grind =] theorem η_Q (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.Q x u) = S.η i x u :=
  (S.toPointwise x).η_Q i u
/-- Smooth non-metric Proposition 1.1(a): `[Q, f] = 0`. -/
theorem Q_f_comm (x : M) (u : TangentSpace I x) : S.Q x (S.f x u) = S.f x (S.Q x u) :=
  (S.toPointwise x).Q_f_comm u
/-- Smooth non-metric Proposition 1.1(a): `η^i ∘ f = 0` (evaluated via `S.f`). -/
@[simp, grind =] theorem η_f_apply (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.f x u) = 0 :=
  (S.toPointwise x).η_f i u
/-- Smooth non-metric `ker f = span {ξ_i}` at every point `x : M`. -/
theorem ker_f_eq_span_ξ (x : M) :
    LinearMap.ker (S.f x) = Submodule.span ℝ (Set.range fun i : Fin p ↦ S.ξ i x) :=
  (S.toPointwise x).ker_f_eq_span_ξ
/-- Smooth non-metric `range f = ⋂_i ker η^i` at every point `x : M` (`main.tex:145`). -/
theorem range_f_eq_iInf_ker_η (x : M) :
    LinearMap.range (S.f x) = ⨅ i : Fin p, LinearMap.ker (S.η i x) :=
  (S.toPointwise x).range_f_eq_iInf_ker_η
/-- Smooth non-metric eq. `\eqref{2.1-D}` (`main.tex:147`): `f u ∈ range f`. -/
theorem f_mem_range (x : M) (u : TangentSpace I x) : S.f x u ∈ LinearMap.range (S.f x) :=
  (S.toPointwise x).f_mem_range u
/-- Smooth non-metric `Q`-invariance of `range f` (`main.tex:149`). -/
theorem Q_mem_range (x : M) {u : TangentSpace I x} (hu : u ∈ LinearMap.range (S.f x)) :
    S.Q x u ∈ LinearMap.range (S.f x) :=
  (S.toPointwise x).Q_mem_range hu
/-- Smooth non-metric Remark 1.3: complementary decomposition `TM = range f ⊕ ker f`. -/
theorem isCompl_range_ker (x : M) : IsCompl (LinearMap.range (S.f x)) (LinearMap.ker (S.f x)) :=
  (S.toPointwise x).isCompl_range_ker

/-- **Proposition 1.1(a)** (smooth non-metric): `f ξ_i = 0`, `η^i ∘ f = 0`, `η^i ∘ Q = η^i`,
and `[Q, f] = 0`. -/
theorem proposition_1_1 :
    (∀ (x : M) (i : Fin p), S.f x (S.ξ i x) = 0) ∧
    (∀ (x : M) (i : Fin p) (u : TangentSpace I x), S.η i x (S.f x u) = 0) ∧
    (∀ (x : M) (i : Fin p) (u : TangentSpace I x), S.η i x (S.Q x u) = S.η i x u) ∧
    (∀ (x : M) (u : TangentSpace I x), S.Q x (S.f x u) = S.f x (S.Q x u)) :=
  ⟨S.f_ξ, S.η_f_apply, S.η_Q, S.Q_f_comm⟩

end WeakAlmostParaF

/-! ### 3. `MetricWeakParaF`: Proposition 1.1, Smoothness, and Splittings (`main.tex:180-268`) -/

namespace MetricWeakParaF

section Basic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-- Proposition 1.1(a), part 1: `f ξ_i = 0` (`main.tex:207`). -/
@[simp, grind =] theorem f_ξ (x : M) (i : Fin p) : S.f x (S.ξ i x) = 0 := by
  have h1 : S.f x (S.f x (S.ξ i x)) = S.Q x (S.ξ i x) - S.ξ i x := by rw [S.f_apply_f]; simp
  have h2 := congrArg (S.f x) h1
  rw [S.f_apply_f_apply_f, map_sub] at h2
  exact sub_eq_self.mp h2.symm

/-- `Q ξ_i = ξ_i` (evaluated via `S.Q`). -/
@[simp, grind =] theorem Q_apply_ξ (x : M) (i : Fin p) : S.Q x (S.ξ i x) = S.ξ i x := by
  rw [S.Q_apply]; exact S.Q_ker x (S.ξ i x) ((S.f_apply x (S.ξ i x)).symm.trans (S.f_ξ x i))

/-- `Q ξ_i = ξ_i` (evaluated via `S.QCLM`). -/
theorem Q_ξ (x : M) (i : Fin p) : S.QCLM x (S.ξ i x) = S.ξ i x :=
  (S.Q_apply x (S.ξ i x)).symm.trans (S.Q_apply_ξ x i)

/-- `Q̃ ξ_i = 0`. -/
@[grind =] theorem Qtilde_ξ (x : M) (i : Fin p) : S.Qtilde x (S.ξ i x) = 0 := by
  simp [Qtilde_apply]

/-- `Q⁻¹ ξ_i = ξ_i`. -/
@[simp, grind =] theorem Qinv_ξ (x : M) (i : Fin p) : S.Qinv x (S.ξ i x) = S.ξ i x := by
  apply S.Q_injective x; simp

/-- Proposition 1.1(b), part 2 (`\eqref{E-Q2-g}`): `Q` is self-adjoint: `g(Q u, v) = g(u, Q v)`. -/
theorem metric_Q_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.Q x u) v = S.metric x u (S.Q x v) := by
  have h1 := S.metric_f_f x u v; have h2 := S.metric_f_f x v u
  rw [S.metric.apply_comm x (S.fCLM x v) (S.fCLM x u),
    S.metric.apply_comm x v (S.QCLM x u)] at h2
  have hsum : (∑ i : Fin p, S.η i x v * S.η i x u) = ∑ i : Fin p, S.η i x u * S.η i x v :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum] at h2; rw [← S.Q_apply x v] at h1; rw [← S.Q_apply x u] at h2; linarith

/-- Self-adjointness of `Q̃ = Q - id`. -/
theorem metric_Qtilde_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.Qtilde x u) v = S.metric x u (S.Qtilde x v) := by
  simp only [Qtilde_apply, map_sub, sub_apply, S.metric_Q_left]

/-- Metric duality (`main.tex:190`): `g(u, ξ_i) = η^i(u)`. -/
@[simp, grind =] theorem metric_apply_ξ (x : M) (u : TangentSpace I x) (i : Fin p) :
    S.metric x u (S.ξ i x) = S.η i x u := by
  have h := S.metric_f_f x u (S.ξ i x)
  have hfξ : S.fCLM x (S.ξ i x) = 0 := (S.f_apply x (S.ξ i x)).symm.trans (S.f_ξ x i)
  rw [hfξ, map_zero, S.Q_ξ] at h
  have hsum : (∑ j : Fin p, S.η j x u * S.η j x (S.ξ i x)) = S.η i x u := by simp [S.η_ξ]
  rw [hsum] at h; linarith

/-- Metric duality in the left slot: `g(ξ_i, u) = η^i(u)`. -/
@[simp, grind =] theorem metric_ξ_apply (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.metric x (S.ξ i x) u = S.η i x u := by rw [S.metric.apply_comm, S.metric_apply_ξ]

/-- Orthonormality of the characteristic frame: `g(ξ_i, ξ_j) = δ_{ij}`. -/
@[grind =] theorem metric_ξ_ξ (x : M) (i j : Fin p) :
    S.metric x (S.ξ i x) (S.ξ j x) = if i = j then 1 else 0 := by
  rw [S.metric_ξ_apply, S.η_apply_ξ]

/-- Proposition 1.1(a), part 3: `η^i ∘ Q = η^i`. -/
@[simp, grind =] theorem η_Q (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.Q x u) = S.η i x u := by
  rw [← S.metric_apply_ξ, S.metric_Q_left, S.Q_apply_ξ, S.metric_apply_ξ]

/-- `η^i ∘ Q̃ = 0`. -/
@[grind =] theorem η_Qtilde (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.Qtilde x u) = 0 := by simp [Qtilde_apply]

/-- `η^i ∘ Q⁻¹ = η^i`. -/
@[simp, grind =] theorem η_Qinv (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.Qinv x u) = S.η i x u := by
  rw [← S.η_Q x i (S.Qinv x u), S.Q_Qinv]

/-- Self-adjointness of `Q⁻¹`: `g(Q⁻¹ u, v) = g(u, Q⁻¹ v)`. -/
theorem metric_Qinv_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.Qinv x u) v = S.metric x u (S.Qinv x v) := by
  calc S.metric x (S.Qinv x u) v
      = S.metric x (S.Qinv x u) (S.Q x (S.Qinv x v)) := by rw [S.Q_Qinv]
    _ = S.metric x (S.Q x (S.Qinv x u)) (S.Qinv x v) := (S.metric_Q_left x _ _).symm
    _ = S.metric x u (S.Qinv x v) := by rw [S.Q_Qinv]

/-- `η^i(u^⊤) = 0`. -/
@[grind =] theorem η_horizProj (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.horizProj x u) = 0 := by simp [horizProj_apply, map_sum, map_smul, S.η_apply_ξ]

/-- `Q` commutes with `horizProj`. -/
theorem Q_horizProj (x : M) (u : TangentSpace I x) :
    S.Q x (S.horizProj x u) = S.horizProj x (S.Q x u) := by
  simp [horizProj_apply, map_sub, map_sum, map_smul]

/-- `f² u = Q (u^⊤)`. -/
theorem f_apply_f_eq_Q_horizProj (x : M) (u : TangentSpace I x) :
    S.f x (S.f x u) = S.Q x (S.horizProj x u) := by
  rw [S.f_apply_f, horizProj_apply, map_sub, map_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, S.Q_apply_ξ]

/-- Every vector in `⋂_i ker η^i` lies in `range f`. -/
theorem mem_range_f_of_forall_η_eq_zero (x : M) {u : TangentSpace I x}
    (hu : ∀ i : Fin p, S.η i x u = 0) : u ∈ LinearMap.range (S.f x) := by
  refine ⟨S.f x (S.Qinv x u), ?_⟩
  rw [S.f_apply_f, S.Q_Qinv]
  have hsum : (∑ i : Fin p, S.η i x (S.Qinv x u) • S.ξ i x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [S.η_Qinv, hu i, zero_smul]
  rw [hsum, sub_zero]

/-- Linear independence of the characteristic vectors `{ξ_i}` at every point. -/
theorem linearIndependent_ξ (x : M) : LinearIndependent ℝ (fun i : Fin p ↦ S.ξ i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h := congrArg (S.η i x) hc
  simp only [map_sum, map_smul, S.η_apply_ξ, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_zero] at h
  exact h

/-- `ker f = span {ξ_i}` at every point `x : M`. -/
theorem ker_f_eq_span_ξ (x : M) :
    LinearMap.ker (S.f x) = Submodule.span ℝ (Set.range fun i : Fin p ↦ S.ξ i x) := by
  apply le_antisymm
  · intro u hu
    have hsq : S.f x (S.f x u) = 0 := by rw [LinearMap.mem_ker.mp hu, map_zero]
    rw [S.f_apply_f_eq_Q_horizProj] at hsq
    have hhoriz : S.horizProj x u = 0 := S.Q_injective x (by rwa [map_zero])
    have hu_eq : u = ∑ i : Fin p, S.η i x u • S.ξ i x := by
      have := S.horizProj_add_vertProj x u; rw [hhoriz, zero_add, vertProj_apply] at this
      exact this.symm
    rw [hu_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (S.f_ξ x i)

/-- `ker f` is a smooth `C^∞` distribution of rank `p` spanned globally by `{ξ_i}`. -/
theorem isDistributionFrameOn_ξ : IsDistributionFrameOn I ∞ S.kerDist S.ξ Set.univ where
  contMDiffOn i := (S.contMDiff_ξ i).contMDiffOn
  linearIndependent _ := S.linearIndependent_ξ _
  span_eq x := by rw [S.kerDist_def, S.ker_f_eq_span_ξ]

/-- `ker f` is a `C^∞` distribution of rank `p` in the sense of `TauCeti`. -/
theorem isContMDiffDistribution_kerDist : IsContMDiffDistribution I ∞ p S.kerDist :=
  S.isDistributionFrameOn_ξ.isContMDiffDistribution

/-! #### Smoothness and Differentiability Helpers -/

/-- Smoothness of `x ↦ f_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_f_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.f x (X x)) := by
  simpa [S.f_apply] using S.contMDiff_f.clm_bundle_apply hX

/-- Smoothness of `x ↦ Q_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_Q_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.Q x (X x)) := by
  simpa [S.Q_apply] using S.contMDiff_Q.clm_bundle_apply hX

/-- `f (u^⊤) = f u`. -/
@[grind =] theorem f_horizProj (x : M) (u : TangentSpace I x) :
    S.f x (S.horizProj x u) = S.f x u := by simp [horizProj_apply, map_sub, map_sum, map_smul]

/-- Smoothness of `Q̃` as a section of `End(TM)`. -/
theorem contMDiff_Qtilde : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.QtildeCLM x)) := by
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) := by
    refine contMDiff_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hxa _ ↦ ?_
    ext v; simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    exact (trivializationAt E (TangentSpace I) a).continuousLinearMapAt_symmL hxa v
  have hsub : (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.QtildeCLM x)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (S.QCLM x - ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
    funext x; congr 1; ext u; simp [S.QtildeCLM_apply, S.Q_apply]
  rw [hsub]; exact S.contMDiff_Q.sub_section hid

/-- Smoothness of `x ↦ Q̃_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_Qtilde_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.Qtilde x (X x)) := by
  simpa [S.QtildeCLM_apply, S.Qtilde_apply, S.Q_apply] using S.contMDiff_Qtilde.clm_bundle_apply hX

/-- Smoothness of `x ↦ η^i_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply (i : Fin p) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η i x (X x)) := by
  rw [show (fun x ↦ S.η i x (X x)) = fun x ↦ S.metric x (S.ξ i x) (X x) from
    funext fun x ↦ (S.metric_ξ_apply x i (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp
      ((S.metric.contMDiff.clm_bundle_apply₂ (S.contMDiff_ξ i) hX) x)).2

/-- Differentiability at `x` of `ξ_i`. -/
theorem mdifferentiableAt_ξ (i : Fin p) (x : M) : MDiffAt (T% (S.ξ i)) x :=
  (S.contMDiff_ξ i).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of `f` as a section of `End(TM)`. -/
theorem mdifferentiableAt_f (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.fCLM y)) x :=
  (S.contMDiff_f x).mdifferentiableAt (by simp)

/-- Differentiability at `x` of `Q` as a section of `End(TM)`. -/
theorem mdifferentiableAt_Q (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.QCLM y)) x :=
  (S.contMDiff_Q x).mdifferentiableAt (by simp)

/-- Differentiability at `x` of `Q̃` as a section of `End(TM)`. -/
theorem mdifferentiableAt_Qtilde (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.QtildeCLM y)) x :=
  (S.contMDiff_Qtilde x).mdifferentiableAt (by simp)

/-- Differentiability at `x` of `y ↦ f_y (Y y)`. -/
theorem mdifferentiableAt_f_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.f y (Y y)) x := by
  simpa [S.f_apply] using (S.mdifferentiableAt_f x).clm_bundle_apply hY

/-- Differentiability at `x` of `y ↦ Q_y (Y y)`. -/
theorem mdifferentiableAt_Q_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.Q y (Y y)) x := by
  simpa [S.Q_apply] using (S.mdifferentiableAt_Q x).clm_bundle_apply hY

/-- Differentiability at `x` of `y ↦ Q̃_y (Y y)`. -/
theorem mdifferentiableAt_Qtilde_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.Qtilde y (Y y)) x := by
  simpa [S.QtildeCLM_apply, S.Qtilde_apply, S.Q_apply] using
    (S.mdifferentiableAt_Qtilde x).clm_bundle_apply hY

/-- Differentiability at `x` of `y ↦ η^i_y (Y y)`. -/
theorem mdifferentiableAt_η_apply (i : Fin p) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ S.η i y (Y y)) x := by
  rw [show (fun y ↦ S.η i y (Y y)) = fun y ↦ S.metric y (S.ξ i y) (Y y) from
    funext fun y ↦ (S.metric_ξ_apply y i (Y y)).symm]
  exact S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_ξ i x) hY

/-! #### Proposition 1.1 Completion and Splittings (General Dimension) -/

/-- Proposition 1.1(a), part 2: `η^i ∘ f = 0`, proved unconditionally from metric compatibility
without finite-dimensionality. -/
@[simp, grind =] theorem η_f (x : M) (i : Fin p) (u : TangentSpace I x) :
    S.η i x (S.f x u) = 0 := by
  have hηQ : ∀ v : TangentSpace I x, S.η i x (S.f x (S.Q x v)) = 0 := fun v ↦ by
    have h1 : S.f x (S.Q x v) = S.Q x (S.f x v) - ∑ k : Fin p, S.η k x (S.f x v) • S.ξ k x :=
      (S.f_apply_f_apply_f x v).symm.trans (S.f_apply_f x (S.f x v))
    rw [h1, map_sub, map_sum, S.η_Q]
    have hsum : (∑ k : Fin p, S.η i x (S.η k x (S.f x v) • S.ξ k x)) = S.η i x (S.f x v) := by
      simp [map_smul, S.η_apply_ξ]
    rw [hsum, sub_self]
  have h := hηQ (S.Qinv x u)
  rwa [S.Q_Qinv] at h

/-- `(f u)^⊤ = f u`. -/
@[grind =] theorem horizProj_f (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.f x u) = S.f x u := by simp [horizProj_apply]

/-- Proposition 1.1(a), part 4: `[Q, f] = 0`, i.e., `Q (f u) = f (Q u)`. -/
theorem Q_f_comm (x : M) (u : TangentSpace I x) : S.Q x (S.f x u) = S.f x (S.Q x u) := by
  have h2 : S.f x (S.f x (S.f x u)) = S.Q x (S.f x u) := by rw [S.f_apply_f]; simp
  exact h2.symm.trans (S.f_apply_f_apply_f x u)

/-- `[Q̃, f] = 0`, i.e., `Q̃ (f u) = f (Q̃ u)`. -/
theorem Qtilde_f_comm (x : M) (u : TangentSpace I x) :
    S.Qtilde x (S.f x u) = S.f x (S.Qtilde x u) := by simp only [Qtilde_apply, map_sub, S.Q_f_comm]

/-- `[Q⁻¹, f] = 0`, i.e., `Q⁻¹ (f u) = f (Q⁻¹ u)`. -/
theorem Qinv_f_comm (x : M) (u : TangentSpace I x) :
    S.Qinv x (S.f x u) = S.f x (S.Qinv x u) := by
  apply S.Q_injective x; rw [S.Q_Qinv, S.Q_f_comm, S.Q_Qinv]

/-- Proposition 1.1(b), part 1 (`\eqref{E-Q2-g}`): `f` is skew-adjoint: `g(f u, v) = -g(u, f v)`. -/
theorem metric_f_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.f x u) v = -S.metric x u (S.f x v) := by
  obtain ⟨w, hw⟩ := S.mem_range_f_of_forall_η_eq_zero x fun i ↦ S.η_horizProj x i v
  have htop : S.metric x (S.f x u) (S.horizProj x v) =
      -S.metric x u (S.f x (S.horizProj x v)) := by
    rw [← hw]
    have hm := S.metric_f_f x u w
    rw [← S.f_apply x u, ← S.f_apply x w, ← S.Q_apply x w] at hm
    rw [hm, S.f_apply_f x w, map_sub, map_sum]
    have hsum : (∑ i : Fin p, S.metric x u (S.η i x w • S.ξ i x)) =
        ∑ i : Fin p, S.η i x u * S.η i x w :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, S.metric_apply_ξ, mul_comm]
    rw [hsum]; ring
  have hbot : S.metric x (S.f x u) (S.vertProj x v) = 0 := by
    rw [vertProj_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_f,
      mul_zero]
  calc S.metric x (S.f x u) v
      = S.metric x (S.f x u) (S.horizProj x v + S.vertProj x v) := by
          rw [S.horizProj_add_vertProj]
    _ = -S.metric x u (S.f x (S.horizProj x v)) := by rw [map_add, htop, hbot, add_zero]
    _ = -S.metric x u (S.f x v) := by rw [S.f_horizProj]

/-- Skew-adjointness of `f` in the right slot: `g(u, f v) = -g(f u, v)`. -/
theorem metric_f_right (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.f x v) = -S.metric x (S.f x u) v := by rw [S.metric_f_left, neg_neg]

/-- Every tangent vector `u` is `g`-orthogonal to `f u`. -/
@[simp, grind =] theorem metric_f_self (x : M) (u : TangentSpace I x) :
    S.metric x (S.f x u) u = 0 := by
  have h := S.metric_f_left x u u; rw [S.metric.apply_comm] at h ⊢; linarith

/-- Every `MetricWeakParaF` yields a pointwise `WeakAlmostParaFPointwise` at each `x : M`. -/
def toPointwise (x : M) : WeakAlmostParaFPointwise (TangentSpace I x) p where
  f := S.f x
  Q := S.Q x
  ξ i := S.ξ i x
  η i := S.η i x
  Q_bijective := by simpa [S.Q_def] using S.Q_bijective x
  f_cube u := by simpa [S.f_apply, S.Q_apply] using S.f_cube x u
  Q_ker u hu := by rw [S.Q_apply]; exact S.Q_ker x u ((S.f_apply x u).symm.trans hu)
  f_sq u := by simpa [S.f_apply, S.Q_apply] using S.f_sq x u
  η_ξ := S.η_ξ x
  η_f := S.η_f x

@[simp]
theorem toPointwise_f (x : M) (u : TangentSpace I x) : (S.toPointwise x).f u = S.f x u := by
  unfold toPointwise; rfl

@[simp]
theorem toPointwise_Q (x : M) (u : TangentSpace I x) : (S.toPointwise x).Q u = S.Q x u := by
  unfold toPointwise; rfl

@[simp]
theorem toPointwise_ξ (x : M) (i : Fin p) : (S.toPointwise x).ξ i = S.ξ i x := by
  unfold toPointwise; rfl

@[simp]
theorem toPointwise_η (x : M) (i : Fin p) (u : TangentSpace I x) :
    (S.toPointwise x).η i u = S.η i x u := by
  unfold toPointwise; rfl

/-- Canonical forgetful functor from `MetricWeakParaF` to smooth non-metric `WeakAlmostParaF`. -/
def toWeakAlmostParaF : WeakAlmostParaF I M p where
  fCLM := S.fCLM
  QCLM := S.QCLM
  contMDiff_f := S.contMDiff_f
  contMDiff_Q := S.contMDiff_Q
  Q_bijective := S.Q_bijective
  f_cube := S.f_cube
  Q_ker := S.Q_ker
  ξ := S.ξ
  η := S.η
  contMDiff_ξ := S.contMDiff_ξ
  f_sq := S.f_sq
  η_ξ := S.η_ξ
  η_f x i u := by simpa [S.f_apply] using S.η_f x i u

/-- `range f = ⋂_i ker η^i` at every point `x : M` (`main.tex:145`). -/
theorem range_f_eq_iInf_ker_η (x : M) :
    LinearMap.range (S.f x) = ⨅ i : Fin p, LinearMap.ker (S.η i x) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr (S.η_f x i u)
  · intro u hu
    exact S.mem_range_f_of_forall_η_eq_zero x fun i ↦
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu i)

/-- Membership in `imgDist`: `u ∈ f(TM) ↔ ∀ i, η^i(u) = 0`. -/
@[simp, grind =] theorem mem_imgDist_iff (x : M) (u : TangentSpace I x) :
    u ∈ S.imgDist x ↔ ∀ i : Fin p, S.η i x u = 0 := by
  rw [imgDist_def, S.range_f_eq_iInf_ker_η, Submodule.mem_iInf]; rfl

/-- Eq. `\eqref{2.1-D}` (`main.tex:147`): `f(TM)` is `f`-invariant (`f u ∈ f(TM)` for all `u`). -/
theorem f_mem_imgDist (x : M) (u : TangentSpace I x) : S.f x u ∈ S.imgDist x :=
  (S.mem_imgDist_iff x (S.f x u)).mpr fun i ↦ S.η_f x i u

/-- `f(TM)` is `Q`-invariant (`main.tex:149`). -/
theorem Q_mem_imgDist (x : M) {u : TangentSpace I x} (hu : u ∈ S.imgDist x) :
    S.Q x u ∈ S.imgDist x :=
  (S.mem_imgDist_iff x (S.Q x u)).mpr fun i ↦ by rw [S.η_Q, (S.mem_imgDist_iff x u).mp hu i]

/-- Every `Q̃ u` lies in `f(TM)`. -/
theorem Qtilde_mem_imgDist (x : M) (u : TangentSpace I x) : S.Qtilde x u ∈ S.imgDist x :=
  (S.mem_imgDist_iff x (S.Qtilde x u)).mpr fun i ↦ S.η_Qtilde x i u

/-- Same-sign `f`-eigenvectors (`μ₁ + μ₂ ≠ 0`) are `g`-orthogonal. -/
theorem metric_eq_zero_of_f_eigen_add_ne_zero (x : M) {μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ ≠ 0)
    {u v : TangentSpace I x} (hu : S.f x u = μ₁ • u) (hv : S.f x v = μ₂ • v) :
    S.metric x u v = 0 := by
  have h := S.metric_f_left x u v
  rw [hu, hv, map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linarith : (μ₁ + μ₂) * S.metric x u v = 0)).resolve_left hμ

/-- Remark 1.3: complementary decomposition `TM = f(TM) ⊕ ker f`. -/
theorem isCompl_imgDist_kerDist (x : M) : IsCompl (S.imgDist x) (S.kerDist x) := by
  refine ⟨Submodule.disjoint_def.mpr fun u hu1 hu2 ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr
    fun u _ ↦ ?_)⟩
  · rw [S.mem_imgDist_iff] at hu1; rw [S.mem_kerDist_iff] at hu2
    have hsq : S.f x (S.f x u) = 0 := by rw [hu2, map_zero]
    rw [S.f_apply_f] at hsq
    have hsum : (∑ i : Fin p, S.η i x u • S.ξ i x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hu1 i, zero_smul]
    rw [hsum, sub_zero] at hsq
    exact S.Q_injective x (by rwa [map_zero])
  · rw [← S.horizProj_add_vertProj x u]
    refine Submodule.add_mem_sup ((S.mem_imgDist_iff x _).mpr fun i ↦ S.η_horizProj x i u) ?_
    rw [kerDist_def, S.ker_f_eq_span_ξ, vertProj_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `ker f` and `f(TM)` are `g`-orthogonal (`main.tex:191`). -/
theorem metric_eq_zero_of_mem_imgDist_kerDist (x : M) {u v : TangentSpace I x}
    (hu : u ∈ S.imgDist x) (hv : v ∈ S.kerDist x) : S.metric x u v = 0 := by
  rw [kerDist_def, S.ker_f_eq_span_ξ, (Submodule.mem_span_range_iff_exists_fun ℝ)] at hv
  obtain ⟨c, rfl⟩ := hv; rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, smul_eq_mul, S.metric_apply_ξ, (S.mem_imgDist_iff x u).mp hu i, mul_zero]

/-- For any nonzero real `μ`, the `μ`-eigenspace of `f` is totally isotropic for `g`. -/
theorem metric_eq_zero_on_f_eigenspace (x : M) {μ : ℝ} (hμ : μ ≠ 0) {u v : TangentSpace I x}
    (hu : S.f x u = μ • u) (hv : S.f x v = μ • v) : S.metric x u v = 0 :=
  S.metric_eq_zero_of_f_eigen_add_ne_zero x (fun h ↦ hμ (by linarith)) hu hv

/-- **Proposition 1.1** (`\eqref{E-Q2-g}`, `main.tex:202-217`): for a metric weak almost
para-`f`-structure, `f ξ_i = 0`, `η^i ∘ f = 0`, `η^i ∘ Q = η^i`, `[Q, f] = 0`, `f` is
`g`-skew-adjoint, and `Q` is `g`-self-adjoint. -/
theorem proposition_1_1 :
    (∀ (x : M) (i : Fin p), S.f x (S.ξ i x) = 0) ∧
    (∀ (x : M) (i : Fin p) (u : TangentSpace I x), S.η i x (S.f x u) = 0) ∧
    (∀ (x : M) (i : Fin p) (u : TangentSpace I x), S.η i x (S.Q x u) = S.η i x u) ∧
    (∀ (x : M) (u : TangentSpace I x), S.Q x (S.f x u) = S.f x (S.Q x u)) ∧
    (∀ (x : M) (u v : TangentSpace I x), S.metric x (S.f x u) v = -S.metric x u (S.f x v)) ∧
    (∀ (x : M) (u v : TangentSpace I x), S.metric x (S.Q x u) v = S.metric x u (S.Q x v)) :=
  ⟨S.f_ξ, S.η_f, S.η_Q, S.Q_f_comm, S.metric_f_left, S.metric_Q_left⟩

end Basic

/-! #### `TauCeti` Paracontact Bridges -/

section ParacontactBridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical `TauCeti.ParacontactStructure` induced by a `MetricWeakParaF` of corank `1` at
`x : M` when `Q_x = id`. -/
def toParacontactStructure (S : MetricWeakParaF I M 1) (x : M) (hQ : ∀ u, S.Q x u = u) :
    TauCeti.ParacontactStructure (TangentSpace I x) :=
  (S.toPointwise x).toParacontactStructure hQ

/-- Canonical `TauCeti.ParacontactMetric` induced by a `MetricWeakParaF` of corank `1` at `x : M`
when `Q_x = id`. -/
def toParacontactMetric (S : MetricWeakParaF I M 1) (x : M) (hQ : ∀ u, S.Q x u = u) :
    TauCeti.ParacontactMetric (TangentSpace I x) where
  toParacontactStructure := S.toParacontactStructure x hQ
  g := (S.metric x).toBilinForm
  g_symm := S.metric.symm x
  g_nondegenerate := S.metric.nondegenerate x
  g_φ_φ u v := by
    change S.metric x (S.f x u) (S.f x v) = -S.metric x u v + S.η 0 x u * S.η 0 x v
    rw [S.f_apply, S.f_apply, S.metric_f_f, ← S.Q_apply, hQ v]; simp

end ParacontactBridges

/-! ### 4. Full Remark 1.3 (`main.tex:241-261`) and Full Remark 1.2 (`main.tex:194-198`) -/

section Remark13

private lemma split_of_f_sq_eq_sq_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) (w : V) {μ : ℝ} (hμ : μ ≠ 0) (hfw : f (f w) = (μ ^ 2) • w) :
    f ((2 * μ)⁻¹ • (f w + μ • w)) = μ • ((2 * μ)⁻¹ • (f w + μ • w)) ∧
    f ((2 * μ)⁻¹ • (μ • w - f w)) = -(μ • ((2 * μ)⁻¹ • (μ • w - f w))) ∧
    (2 * μ)⁻¹ • (f w + μ • w) + (2 * μ)⁻¹ • (μ • w - f w) = w := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_smul, map_add, hfw, smul_add, smul_smul]
    rw [add_comm (a := ((2 * μ)⁻¹ * μ ^ 2) • w)]; congr 1 <;> congr 1 <;> ring
  · simp only [map_smul, map_sub, hfw, smul_sub, smul_smul]
    rw [show (2 * μ)⁻¹ * μ = μ * (2 * μ)⁻¹ by ring,
      show (2 * μ)⁻¹ * μ ^ 2 = μ * ((2 * μ)⁻¹ * μ) by ring]; module
  · rw [← smul_add, show f w + μ • w + (μ • w - f w) = (2 * μ) • w by module,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), one_smul]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

omit [FiniteDimensional ℝ E] in
private lemma injective_metric_dual_of_sup (x : M)
    {A B : Submodule ℝ (TangentSpace I x)} (hsup : A ⊔ B = S.imgDist x)
    (hiso : ∀ u ∈ A, ∀ v ∈ A, S.metric x u v = 0) :
    Function.Injective
      ({ toFun := fun u : A ↦ LinearMap.domRestrict (S.metric x u.1).toLinearMap B
         map_add' := fun _ _ ↦ by ext; simp
         map_smul' := fun _ _ ↦ by ext; simp } : A →ₗ[ℝ] Module.Dual ℝ B) := by
  rw [injective_iff_map_eq_zero]; intro u hu; ext
  refine (S.metric.nondegenerate x).1 u.1 fun w ↦ ?_
  change S.metric x u.1 w = 0
  rw [← S.horizProj_add_vertProj x w, map_add]
  have hvert : S.metric x u.1 (S.vertProj x w) = 0 := by
    refine S.metric_eq_zero_of_mem_imgDist_kerDist x (hsup.le (Submodule.mem_sup_left u.2)) ?_
    rw [kerDist_def, S.ker_f_eq_span_ξ, vertProj_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hhor : S.horizProj x w ∈ A ⊔ B := by
    rw [hsup, S.mem_imgDist_iff]; exact fun i ↦ S.η_horizProj x i w
  obtain ⟨va, hva, vb, hvb, hvw⟩ := Submodule.mem_sup.mp hhor
  rw [← hvw, map_add, hvert, add_zero, hiso u.1 u.2 va hva, zero_add]
  exact congrArg (fun φ : Module.Dual ℝ B ↦ φ ⟨vb, hvb⟩) hu

private lemma finrank_eq_of_isCompl_imgDist_isotropic (x : M)
    {Dpos Dneg : Submodule ℝ (TangentSpace I x)} (hsup : Dpos ⊔ Dneg = S.imgDist x)
    (hisoPos : ∀ u ∈ Dpos, ∀ v ∈ Dpos, S.metric x u v = 0)
    (hisoNeg : ∀ u ∈ Dneg, ∀ v ∈ Dneg, S.metric x u v = 0) :
    Module.finrank ℝ Dpos = Module.finrank ℝ Dneg := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact le_antisymm
    ((LinearMap.finrank_le_finrank_of_injective
      (S.injective_metric_dual_of_sup x hsup hisoPos)).trans_eq Subspace.dual_finrank_eq)
    ((LinearMap.finrank_le_finrank_of_injective
      (S.injective_metric_dual_of_sup x ((sup_comm (a := Dneg) (b :=
        Dpos)).trans hsup) hisoNeg)).trans_eq
      Subspace.dual_finrank_eq)

/-- Remark 1.3 (scalar `Q` case): if `Q` acts on `f(TM)` as multiplication by `μ²` (`μ ≠ 0`), then
`f(TM) = E_{+μ}(f) ⊕ E_{-μ}(f)` with equal dimensions `dim E_{+μ}(f) = dim E_{-μ}(f)`. -/
theorem eigenspace_f_isCompl_and_finrank_eq (x : M) {μ : ℝ} (hμ : μ ≠ 0)
    (hQ : ∀ u ∈ S.imgDist x, S.Q x u = (μ ^ 2) • u) :
    let Dpos : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.f x - μ • LinearMap.id)
    let Dneg : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.f x + μ • LinearMap.id)
    Dpos ⊓ Dneg = ⊥ ∧ Dpos ⊔ Dneg = S.imgDist x ∧
      Module.finrank ℝ Dpos = Module.finrank ℝ Dneg := by
  intro Dpos Dneg
  have hDpos_mem : ∀ u, u ∈ Dpos ↔ S.f x u = μ • u := fun u ↦ by simp [Dpos, sub_eq_zero]
  have hDneg_mem : ∀ u, u ∈ Dneg ↔ S.f x u = -(μ • u) := fun u ↦ by
    simp [Dneg, add_eq_zero_iff_eq_neg]
  have hDpos_le : Dpos ≤ S.imgDist x := fun u hu ↦ (S.mem_imgDist_iff x u).mpr fun i ↦ by
    have h0 := S.η_f x i u; rw [(hDpos_mem u).mp hu, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hμ
  have hDneg_le : Dneg ≤ S.imgDist x := fun u hu ↦ (S.mem_imgDist_iff x u).mpr fun i ↦ by
    have h0 := S.η_f x i u
    rw [(hDneg_mem u).mp hu, map_neg, map_smul, smul_eq_mul, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hμ
  have hdisj : Dpos ⊓ Dneg = ⊥ := eq_bot_iff.mpr fun u ⟨h1, h2⟩ ↦ by
    have hsub : μ • u = -(μ • u) := ((hDpos_mem u).mp h1).symm.trans ((hDneg_mem u).mp h2)
    have h2μ : (2 * μ) • u = 0 := by
      calc (2 * μ) • u = μ • u + μ • u := by rw [mul_smul, two_smul]
        _ = 0 := by nth_rw 2 [hsub]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2μ).resolve_left (mul_ne_zero two_ne_zero hμ)
  have hsup : Dpos ⊔ Dneg = S.imgDist x := le_antisymm (sup_le hDpos_le hDneg_le) fun u hu ↦ by
    have hf2 : S.f x (S.f x u) = (μ ^ 2) • u := by
      rw [S.f_apply_f, hQ u hu]
      have hsum : (∑ i : Fin p, S.η i x u • S.ξ i x) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(S.mem_imgDist_iff x u).mp hu i, zero_smul]
      rw [hsum, sub_zero]
    obtain ⟨hup, hum, heq⟩ := split_of_f_sq_eq_sq_smul (S.f x) u hμ hf2
    rw [← heq]; exact Submodule.add_mem_sup ((hDpos_mem _).mpr hup) ((hDneg_mem _).mpr hum)
  refine ⟨hdisj, hsup, S.finrank_eq_of_isCompl_imgDist_isotropic x hsup
    (fun u hu v hv ↦ S.metric_eq_zero_on_f_eigenspace x hμ ((hDpos_mem u).mp hu)
      ((hDpos_mem v).mp hv))
    (fun u hu v hv ↦ S.metric_eq_zero_on_f_eigenspace x (neg_ne_zero.mpr hμ)
      (by rw [(hDneg_mem u).mp hu, neg_smul]) (by rw [(hDneg_mem v).mp hv, neg_smul]))⟩

/-- Remark 1.3 (scalar `Q` case, dimension formula): if `Q` acts on `f(TM)` as multiplication by
`μ²` (`μ ≠ 0`), then `dim f(T_x M) = 2 * dim E_{+μ}(f_x)`. -/
theorem finrank_imgDist_eq_two_mul_of_scalar_Q (x : M) {μ : ℝ} (hμ : μ ≠ 0)
    (hQ : ∀ u ∈ S.imgDist x, S.Q x u = (μ ^ 2) • u) :
    let Dpos : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.f x - μ • LinearMap.id)
    Module.finrank ℝ (S.imgDist x) = 2 * Module.finrank ℝ Dpos := by
  intro Dpos
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  obtain ⟨hdisj, hsup, hdim⟩ := S.eigenspace_f_isCompl_and_finrank_eq x hμ hQ
  have h := Submodule.finrank_sup_add_finrank_inf_eq Dpos
    (LinearMap.ker (S.f x + μ • LinearMap.id))
  rw [hsup, hdisj, finrank_bot, add_zero, ← hdim] at h
  change Module.finrank ℝ (S.imgDist x) = Module.finrank ℝ Dpos + Module.finrank ℝ Dpos at h
  rw [← two_mul] at h
  exact h

/-- Remark 1.3 (general positive-definite symmetric `Q` and 3-way decomposition):
for any symmetric positive-definite bilinear form `B` on `T_x M` making `Q_x` symmetric and
positive definite, `f(T_x M)` splits as the direct sum `D_+ ⊕ D_-` of positive and negative
eigenspaces of `f_x` of equal dimension, and `T_x M = (D_+ ⊕ D_-) ⊕ ker f_x`. -/
theorem eigenspace_f_decomp_of_posDef_Q (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB_symm : B.IsSymm) (hB_pos : ∀ u ≠ 0, 0 < B u u)
    (hQ_symm : ∀ u v, B (S.Q x u) v = B u (S.Q x v))
    (hQ_pos : ∀ u ≠ 0, 0 < B (S.Q x u) u) :
    let Dpos : Submodule ℝ (TangentSpace I x) :=
      ⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S.f x - μ • LinearMap.id)
    let Dneg : Submodule ℝ (TangentSpace I x) :=
      ⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S.f x + μ • LinearMap.id)
    Dpos ⊓ Dneg = ⊥ ∧ Dpos ⊔ Dneg = S.imgDist x ∧
      Module.finrank ℝ Dpos = Module.finrank ℝ Dneg ∧
      Disjoint (Dpos ⊔ Dneg) (S.kerDist x) ∧
      (Dpos ⊔ Dneg) ⊔ S.kerDist x = ⊤ := by
  intro Dpos Dneg
  let V := TangentSpace I x
  let _ : FiniteDimensional ℝ V := ‹FiniteDimensional ℝ E›
  let eW : (Unit → V) ≃ₗ[ℝ] V := LinearEquiv.funUnique Unit ℝ V
  let core : InnerProductSpace.Core ℝ (Unit → V) :=
    { inner := fun u v ↦ B (u ()) (v ())
      conj_inner_symm := fun u v ↦ hB_symm.eq (v ()) (u ())
      re_inner_nonneg := fun u ↦ by
        by_cases hu : u () = 0
        · simp [hu]
        · exact (hB_pos (u ()) hu).le
      definite := fun u hu ↦ by
        ext ⟨⟩
        by_contra h
        exact (hB_pos (u ()) h).ne' hu
      add_left := fun u v w ↦ B.add_left (u ()) (v ()) (w ())
      smul_left := fun u v r ↦ B.smul_left r (u ()) (v ()) }
  let _ : NormedAddCommGroup (Unit → V) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Unit → V) := InnerProductSpace.ofCore core.toCore
  let QW : (Unit → V) →ₗ[ℝ] (Unit → V) := eW.symm.toLinearMap ∘ₗ S.Q x ∘ₗ eW.toLinearMap
  have hQW_symm : QW.IsSymmetric := fun u v ↦ hQ_symm (u ()) (v ())
  let d := Module.finrank ℝ (Unit → V)
  let b := hQW_symm.eigenvectorBasis (rfl : Module.finrank ℝ (Unit → V) = d)
  have hDpos_le : Dpos ≤ S.imgDist x := iSup₂_le fun μ hμ u hu ↦
    (S.mem_imgDist_iff x u).mpr fun i ↦ by
      have hfu : S.f x u = μ • u := sub_eq_zero.mp hu
      have h0 := S.η_f x i u; rw [hfu, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hμ.ne'
  have hDneg_le : Dneg ≤ S.imgDist x := iSup₂_le fun μ hμ u hu ↦
    (S.mem_imgDist_iff x u).mpr fun i ↦ by
      have hfu : S.f x u = -(μ • u) := add_eq_zero_iff_eq_neg.mp hu
      have h0 := S.η_f x i u; rw [hfu, map_neg, map_smul, smul_eq_mul, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hμ.ne'
  have hdisj : Dpos ⊓ Dneg = ⊥ := by
    rw [← disjoint_iff]
    have h1 : Dpos = ⨆ μ ∈ Set.Ioi (0 : ℝ), Module.End.eigenspace (S.f x) μ :=
      le_antisymm
        (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ hμ fun _ hu ↦
          Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hu))
        (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ hμ fun _ hu ↦
          sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hu))
    have h2 : Dneg = ⨆ μ ∈ Set.Iio (0 : ℝ), Module.End.eigenspace (S.f x) μ :=
      le_antisymm
        (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le (-μ) (neg_lt_zero.mpr hμ) fun _ hu ↦ by
          simp only [Module.End.mem_eigenspace_iff, neg_smul]; exact add_eq_zero_iff_eq_neg.mp hu)
        (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le (-μ) (neg_pos.mpr hμ) fun _ hu ↦ by
          rw [Module.End.mem_eigenspace_iff] at hu
          simp [LinearMap.mem_ker, hu])
    rw [h1, h2]
    exact (Module.End.eigenspaces_iSupIndep (S.f x)).disjoint_biSup_biSup
      (Set.Ioi_disjoint_Iio_same (a := (0 : ℝ)))
  have hsup : Dpos ⊔ Dneg = S.imgDist x := le_antisymm (sup_le hDpos_le hDneg_le) fun u hu ↦ by
    have hw_mem : ∀ k : Fin d, S.horizProj x (eW (b k)) ∈ Dpos ⊔ Dneg := fun k ↦ by
      let vk : V := eW (b k); let lam : ℝ := hQW_symm.eigenvalues rfl k
      have hvk_ne : vk ≠ 0 := fun h0 ↦ by
        have hb0 : b k = 0 := eW.injective (by simpa [vk] using h0)
        simpa [hb0] using b.orthonormal.1 k
      have hQvk : S.Q x vk = lam • vk := by
        simpa only [QW, vk, lam, b, d, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, map_smul, RCLike.ofReal_real_eq_id, id_eq] using
          congrArg eW (hQW_symm.apply_eigenvectorBasis rfl k)
      have hlam_pos : 0 < lam := by
        have h1 := hQ_pos vk hvk_ne; rw [hQvk, B.smul_left] at h1
        exact pos_of_mul_pos_left h1 (hB_pos vk hvk_ne).le
      let μ : ℝ := Real.sqrt lam; have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam_pos
      let wk : V := S.horizProj x vk
      have hfwk : S.f x (S.f x wk) = (μ ^ 2) • wk := by
        calc S.f x (S.f x wk)
            = S.horizProj x (S.f x (S.f x vk)) := by rw [S.f_horizProj, S.horizProj_f]
          _ = S.horizProj x (S.Q x vk - ∑ i : Fin p, S.η i x vk • S.ξ i x) := by rw [S.f_apply_f]
          _ = lam • wk := by
                rw [hQvk, map_sub, map_smul, map_sum]
                have hsum : (∑ i : Fin p, S.horizProj x (S.η i x vk • S.ξ i x)) = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by simp [map_smul, horizProj_apply, S.η_apply_ξ]
                rw [hsum, sub_zero]
          _ = (μ ^ 2) • wk := by rw [Real.sq_sqrt hlam_pos.le]
      obtain ⟨hup, hum, heq⟩ := split_of_f_sq_eq_sq_smul (S.f x) wk hμ_pos.ne' hfwk
      change wk ∈ Dpos ⊔ Dneg; rw [← heq]
      exact Submodule.add_mem_sup
        (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ_pos (sub_eq_zero.mpr hup)))
        (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ_pos
          (add_eq_zero_iff_eq_neg.mpr hum)))
    have hu_hor : S.horizProj x u = u := by
      rw [horizProj_apply]
      have hsum : (∑ i : Fin p, S.η i x u • S.ξ i x) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(S.mem_imgDist_iff x u).mp hu i, zero_smul]
      rw [hsum, sub_zero]
    have hu_exp : u = ∑ k : Fin d, b.repr (eW.symm u) k • eW (b k) := by
      simpa [map_sum, map_smul] using congrArg eW (b.sum_repr (eW.symm u)).symm
    have hu_wk : u = ∑ k : Fin d, b.repr (eW.symm u) k • S.horizProj x (eW (b k)) := by
      conv_lhs => rw [← hu_hor, hu_exp, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hu_wk]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hw_mem k)
  have hisoPos : ∀ u ∈ Dpos, ∀ v ∈ Dpos, S.metric x u v = 0 := fun u hu v hv ↦ by
    refine Submodule.iSup_induction (motive := fun w ↦ S.metric x w v = 0) _ hu
      (fun μ w hwμ ↦ Submodule.iSup_induction (motive := fun z ↦ S.metric x z v = 0) _ hwμ
        (fun hμ z hzμ ↦ Submodule.iSup_induction (motive := fun y ↦ S.metric x z y = 0) _ hv
          (fun ν y hyν ↦ Submodule.iSup_induction (motive := fun y' ↦ S.metric x z y' = 0) _ hyν
            (fun hν y' hyν' ↦ S.metric_eq_zero_of_f_eigen_add_ne_zero x (by linarith)
              (sub_eq_zero.mp hzμ) (sub_eq_zero.mp hyν'))
            (by simp) fun a b ha hb ↦ by rw [map_add, ha, hb, zero_add])
          (by simp) fun a b ha hb ↦ by rw [map_add, ha, hb, zero_add])
        (by simp) fun a b ha hb ↦ by rw [map_add, add_apply, ha, hb, zero_add])
      (by simp) fun a b ha hb ↦ by rw [map_add, add_apply, ha, hb, zero_add]
  have hisoNeg : ∀ u ∈ Dneg, ∀ v ∈ Dneg, S.metric x u v = 0 := fun u hu v hv ↦ by
    refine Submodule.iSup_induction (motive := fun w ↦ S.metric x w v = 0) _ hu
      (fun μ w hwμ ↦ Submodule.iSup_induction (motive := fun z ↦ S.metric x z v = 0) _ hwμ
        (fun hμ z hzμ ↦ Submodule.iSup_induction (motive := fun y ↦ S.metric x z y = 0) _ hv
          (fun ν y hyν ↦ Submodule.iSup_induction (motive := fun y' ↦ S.metric x z y' = 0) _ hyν
            (fun hν y' hyν' ↦ S.metric_eq_zero_of_f_eigen_add_ne_zero x (μ₁ := -μ) (μ₂ := -ν)
              (by linarith)
              (by simpa [neg_smul] using add_eq_zero_iff_eq_neg.mp hzμ)
              (by simpa [neg_smul] using add_eq_zero_iff_eq_neg.mp hyν'))
            (by simp) fun a b ha hb ↦ by rw [map_add, ha, hb, zero_add])
          (by simp) fun a b ha hb ↦ by rw [map_add, ha, hb, zero_add])
        (by simp) fun a b ha hb ↦ by rw [map_add, add_apply, ha, hb, zero_add])
      (by simp) fun a b ha hb ↦ by rw [map_add, add_apply, ha, hb, zero_add]
  have hcompl := S.isCompl_imgDist_kerDist x
  refine ⟨hdisj, hsup, S.finrank_eq_of_isCompl_imgDist_isotropic x hsup hisoPos hisoNeg, ?_, ?_⟩
  · rw [hsup]; exact hcompl.disjoint
  · rw [hsup]; exact hcompl.codisjoint.eq_top

/-- Remark 1.3 (general positive-definite `Q` case, dimension formula): for any symmetric
positive-definite bilinear form `B` on `T_x M` making `Q_x` symmetric and positive definite,
`dim f(T_x M) = 2 * dim D_+`. -/
theorem finrank_imgDist_eq_two_mul_of_posDef_Q (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB_symm : B.IsSymm) (hB_pos : ∀ u ≠ 0, 0 < B u u)
    (hQ_symm : ∀ u v, B (S.Q x u) v = B u (S.Q x v))
    (hQ_pos : ∀ u ≠ 0, 0 < B (S.Q x u) u) :
    let Dpos : Submodule ℝ (TangentSpace I x) :=
      ⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S.f x - μ • LinearMap.id)
    Module.finrank ℝ (S.imgDist x) = 2 * Module.finrank ℝ Dpos := by
  intro Dpos
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  obtain ⟨hdisj, hsup, hdim, _, _⟩ :=
    S.eigenspace_f_decomp_of_posDef_Q x B hB_symm hB_pos hQ_symm hQ_pos
  have h := Submodule.finrank_sup_add_finrank_inf_eq Dpos
    (⨆ (μ : ℝ) (_ : 0 < μ), LinearMap.ker (S.f x + μ • LinearMap.id))
  rw [hsup, hdisj, finrank_bot, add_zero, ← hdim] at h
  change Module.finrank ℝ (S.imgDist x) = Module.finrank ℝ Dpos + Module.finrank ℝ Dpos at h
  rw [← two_mul] at h
  exact h

end Remark13

end MetricWeakParaF

section Remark12

/-- Remark 1.2 (`main.tex:194-198`): if `P` is a pointwise weak almost para-`f`-structure on a
finite-dimensional real vector space `V` and `e` is a basis of `range P.f` in which `P.f` has a
skew-symmetric matrix, then `g(u, v) = ⟨u^⊤, v^⊤⟩_e + ∑ i, η^i(u) η^i(v)` is a symmetric
nondegenerate bilinear form satisfying the compatibility identity
`g(f u, f v) = -g(u, Q v) + ∑ i, η^i(u) η^i(v)`. -/
theorem compatibleMetricAt_of_skewFrame
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {p : ℕ}
    (P : WeakAlmostParaFPointwise V p)
    {ι : Type*} (e : Module.Basis ι ℝ (LinearMap.range P.f))
    (hskew : ∀ a b : ι,
      e.repr ⟨P.f (e a : V), (e a : V), rfl⟩ b =
        -e.repr ⟨P.f (e b : V), (e b : V), rfl⟩ a) :
    ∃ g : LinearMap.BilinForm ℝ V,
      g.IsSymm ∧ g.Nondegenerate ∧
      ∀ u v : V, g (P.f u) (P.f v) = -g u (P.Q v) + ∑ i : Fin p, P.η i u * P.η i v := by
  have : Finite ι := Module.Finite.finite_basis e
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let projR : V →ₗ[ℝ] LinearMap.range P.f :=
    { toFun := fun u ↦ ⟨P.horizProj u, P.horizProj_mem_range u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add P.horizProj u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul P.horizProj c u) }
  let fR : LinearMap.range P.f →ₗ[ℝ] LinearMap.range P.f :=
    { toFun := fun x ↦ ⟨P.f x.1, x.1, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add P.f x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul P.f c x.1) }
  let innerR : LinearMap.BilinForm ℝ (LinearMap.range P.f) :=
    ∑ c : ι, (Finsupp.lapply c ∘ₗ e.repr.toLinearMap).smulRight
      (Finsupp.lapply c ∘ₗ e.repr.toLinearMap)
  have hinnerR : ∀ x y : LinearMap.range P.f,
      innerR x y = ∑ c : ι, e.repr x c * e.repr y c := fun x y ↦ by
    simp [innerR, LinearMap.sum_apply, smul_eq_mul]
  have hinnerR_skew : ∀ x y : LinearMap.range P.f, innerR (fR x) y = -innerR x (fR y) :=
    fun x y ↦ by
    have hbasis : ∀ a b : ι, innerR (fR (e a)) (e b) = -innerR (e a) (fR (e b)) := fun a b ↦ by
      rw [hinnerR, hinnerR]
      simp only [e.repr_self, Finsupp.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hskew a b
    calc innerR (fR x) y
        = innerR (fR (∑ a : ι, e.repr x a • e a)) (∑ b : ι, e.repr y b • e b) := by
            rw [e.sum_repr x, e.sum_repr y]
      _ = ∑ a : ι, ∑ b : ι, e.repr x a * e.repr y b * innerR (fR (e a)) (e b) := by
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = -∑ a : ι, ∑ b : ι, e.repr x a * e.repr y b * innerR (e a) (fR (e b)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hbasis a b]; ring
      _ = -innerR (∑ a : ι, e.repr x a • e a) (fR (∑ b : ι, e.repr y b • e b)) := by
            congr 1
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = -innerR x (fR y) := by rw [e.sum_repr x, e.sum_repr y]
  let g : LinearMap.BilinForm ℝ V :=
    innerR.compl₁₂ projR projR + ∑ i : Fin p, (P.η i).smulRight (P.η i)
  have hg_apply : ∀ u v : V,
      g u v = (∑ c : ι, e.repr (projR u) c * e.repr (projR v) c) +
        ∑ i : Fin p, P.η i u * P.η i v := fun u v ↦ by
    simp [g, hinnerR, LinearMap.sum_apply, smul_eq_mul]
  refine ⟨g, ⟨fun u v ↦ ?_⟩, ?_, fun u v ↦ ?_⟩
  · rw [hg_apply, hg_apply]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · have hpos : ∀ u ≠ 0, 0 < g u u := fun u hu ↦ by
      rw [hg_apply]
      have hnonneg1 : 0 ≤ ∑ c : ι, e.repr (projR u) c * e.repr (projR u) c :=
        Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _
      have hnonneg2 : 0 ≤ ∑ i : Fin p, P.η i u * P.η i u :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      by_contra hle; push Not at hle
      have hz1 : (∑ c : ι, e.repr (projR u) c * e.repr (projR u) c) = 0 := by linarith
      have hz2 : (∑ i : Fin p, P.η i u * P.η i u) = 0 := by linarith
      have hc : ∀ c : ι, e.repr (projR u) c = 0 := fun c ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ mul_self_nonneg _)).mp hz1 c (Finset.mem_univ c))
      have hη : ∀ i : Fin p, P.η i u = 0 := fun i ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ mul_self_nonneg _)).mp hz2 i (Finset.mem_univ i))
      have hproj0 : P.horizProj u = 0 :=
        congrArg Subtype.val ((e.repr.map_eq_zero_iff).mp (Finsupp.ext hc))
      apply hu
      calc u = P.horizProj u + ∑ i : Fin p, P.η i u • P.ξ i := by simp [P.horizProj_apply]
        _ = 0 := by simp [hproj0, hη]
    exact ⟨fun u hu ↦ by_contra fun hne ↦ (hpos u hne).ne' (hu u),
      fun v hv ↦ by_contra fun hne ↦ (hpos v hne).ne' (hv v)⟩
  · have hpf_proj : ∀ w : V, projR (P.f w) = fR (projR w) := fun w ↦
      Subtype.ext ((P.horizProj_f w).trans (P.f_horizProj w).symm)
    have hff_proj : ∀ w : V, fR (fR (projR w)) = projR (P.Q w) := fun w ↦
      Subtype.ext (by
        change P.f (P.f (P.horizProj w)) = P.horizProj (P.Q w)
        simp [P.f_sq, P.horizProj_apply, P.η_Q])
    rw [hg_apply, hg_apply]
    have hsum_f : (∑ i : Fin p, P.η i (P.f u) * P.η i (P.f v)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [P.η_f, zero_mul]
    have hsum_Q : (∑ i : Fin p, P.η i u * P.η i (P.Q v)) = ∑ i : Fin p, P.η i u * P.η i v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [P.η_Q]
    rw [hsum_f, add_zero, hsum_Q, ← hinnerR, hpf_proj u, hpf_proj v,
      hinnerR_skew (projR u) (fR (projR v)), hff_proj v, hinnerR]
    ring

/-- Remark 1.2 (`main.tex:194-198`, global tangent-space frame variant): if `P` is a pointwise
weak almost para-`f`-structure on a finite-dimensional real vector space `V` and `e` is a basis
of `V` in which `P.f` has a skew-symmetric matrix, then `V` admits a symmetric nondegenerate
bilinear form `g` satisfying `g(f u, f v) = -g(u, Q v) + ∑ i, η^i(u) η^i(v)`. -/
theorem compatibleMetricAt_of_totalSkewFrame
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {p : ℕ}
    (P : WeakAlmostParaFPointwise V p)
    {ι : Type*} (e : Module.Basis ι ℝ V)
    (hskew : ∀ a b : ι, e.repr (P.f (e a)) b = -e.repr (P.f (e b)) a) :
    ∃ g : LinearMap.BilinForm ℝ V,
      g.IsSymm ∧ g.Nondegenerate ∧
      ∀ u v : V, g (P.f u) (P.f v) = -g u (P.Q v) + ∑ i : Fin p, P.η i u * P.η i v := by
  have : Finite ι := Module.Finite.finite_basis e
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let innerV : LinearMap.BilinForm ℝ V :=
    ∑ c : ι, (Finsupp.lapply c ∘ₗ e.repr.toLinearMap).smulRight
      (Finsupp.lapply c ∘ₗ e.repr.toLinearMap)
  have hinnerV : ∀ u v : V, innerV u v = ∑ c : ι, e.repr u c * e.repr v c := fun u v ↦ by
    simp [innerV, LinearMap.sum_apply, smul_eq_mul]
  have hinnerV_skew : ∀ u v : V, innerV (P.f u) v = -innerV u (P.f v) := fun u v ↦ by
    have hbasis : ∀ a b : ι, innerV (P.f (e a)) (e b) = -innerV (e a) (P.f (e b)) := fun a b ↦ by
      rw [hinnerV, hinnerV]
      simp only [e.repr_self, Finsupp.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hskew a b
    calc innerV (P.f u) v
        = innerV (P.f (∑ a : ι, e.repr u a • e a)) (∑ b : ι, e.repr v b • e b) := by
            rw [e.sum_repr u, e.sum_repr v]
      _ = ∑ a : ι, ∑ b : ι, e.repr u a * e.repr v b * innerV (P.f (e a)) (e b) := by
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = -∑ a : ι, ∑ b : ι, e.repr u a * e.repr v b * innerV (e a) (P.f (e b)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hbasis a b]; ring
      _ = -innerV (∑ a : ι, e.repr u a • e a) (P.f (∑ b : ι, e.repr v b • e b)) := by
            congr 1
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = -innerV u (P.f v) := by rw [e.sum_repr u, e.sum_repr v]
  let g : LinearMap.BilinForm ℝ V :=
    innerV.compl₁₂ P.horizProj P.horizProj + ∑ i : Fin p, (P.η i).smulRight (P.η i)
  have hg_apply : ∀ u v : V,
      g u v = (∑ c : ι, e.repr (P.horizProj u) c * e.repr (P.horizProj v) c) +
        ∑ i : Fin p, P.η i u * P.η i v := fun u v ↦ by
    change innerV (P.horizProj u) (P.horizProj v) +
      (∑ i : Fin p, (P.η i).smulRight (P.η i)) u v = _
    rw [hinnerV, LinearMap.sum_apply]
    simp [smul_eq_mul]
  refine ⟨g, ⟨fun u v ↦ ?_⟩, ?_, fun u v ↦ ?_⟩
  · rw [hg_apply, hg_apply]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · have hpos : ∀ u ≠ 0, 0 < g u u := fun u hu ↦ by
      rw [hg_apply]
      have hnonneg1 : 0 ≤ ∑ c : ι, e.repr (P.horizProj u) c * e.repr (P.horizProj u) c :=
        Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _
      have hnonneg2 : 0 ≤ ∑ i : Fin p, P.η i u * P.η i u :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      by_contra hle; push Not at hle
      have hz1 : (∑ c : ι, e.repr (P.horizProj u) c * e.repr (P.horizProj u) c) = 0 := by linarith
      have hz2 : (∑ i : Fin p, P.η i u * P.η i u) = 0 := by linarith
      have hc : ∀ c : ι, e.repr (P.horizProj u) c = 0 := fun c ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ mul_self_nonneg _)).mp hz1 c (Finset.mem_univ c))
      have hη : ∀ i : Fin p, P.η i u = 0 := fun i ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ mul_self_nonneg _)).mp hz2 i (Finset.mem_univ i))
      have hproj0 : P.horizProj u = 0 := (e.repr.map_eq_zero_iff).mp (Finsupp.ext hc)
      apply hu
      calc u = P.horizProj u + ∑ i : Fin p, P.η i u • P.ξ i := by simp [P.horizProj_apply]
        _ = 0 := by simp [hproj0, hη]
    exact ⟨fun u hu ↦ by_contra fun hne ↦ (hpos u hne).ne' (hu u),
      fun v hv ↦ by_contra fun hne ↦ (hpos v hne).ne' (hv v)⟩
  · have hQ_hor : ∀ w : V, P.f (P.f (P.horizProj w)) = P.horizProj (P.Q w) := fun w ↦ by
      simp [P.f_sq, P.horizProj_apply, P.η_Q]
    rw [hg_apply, hg_apply]
    have hsum_f : (∑ i : Fin p, P.η i (P.f u) * P.η i (P.f v)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [P.η_f, zero_mul]
    have hsum_Q : (∑ i : Fin p, P.η i u * P.η i (P.Q v)) = ∑ i : Fin p, P.η i u * P.η i v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [P.η_Q]
    rw [hsum_f, add_zero, hsum_Q,
      ← hinnerV (P.horizProj (P.f u)) (P.horizProj (P.f v)),
      ← hinnerV (P.horizProj u) (P.horizProj (P.Q v)),
      P.horizProj_f, P.horizProj_f, ← P.f_horizProj u, ← P.f_horizProj v,
      hinnerV_skew (P.horizProj u) (P.f (P.horizProj v)), hQ_hor v]
    ring

end Remark12

end Papers.arxiv_2306_03062
