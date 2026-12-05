module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# H-Polytopes, Active-Constraint Vertex Criterion, and State Polytopes (`arXiv:2309.01928v1`)

This module formalizes Appendix 1 (Theorem 12) and the polyhedral/extremality structure of
$l(M, S)$ and $\varphi(M, S)$ from Section 3.1 of László E. Szabó, Márton Gömöri, and Zalán
Gyenis, *Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v1`):

1. **Appendix 1, Theorem 12**: H-polytopes `hPolytope ω b`
   identified with `TauCeti.polyhedron` and shown to satisfy `TauCeti.IsConvexPolyhedron`, and
   Theorem 12 characterizing extreme points via `Submodule.span ℝ (ω '' activeIndexSet ω b f) = ⊤`
   via `TauCeti.mem_extremePoints_polyhedron_iff`.
2. **State polytopes**: convexity and `TauCeti.IsConvexPolyhedron` for `S.lPolytope` and
   `S.phiPolytope`, plus the forward extremality of binary vectors in both polytopes.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

/-! ### Appendix 1: H-Polytopes and Theorem 12 via `TauCeti.polyhedron` -/

/-- The H-polytope (polyhedron) in $\mathbb{R}^\iota$ defined by the system of linear inequalities
$\langle \vec{\omega}_\mu, \vec{f} \rangle - b_\mu \le 0$ for all $\mu \in I$
(Appendix 1, equation `\label{eq:egyenlotlensegek}`). -/
def hPolytope {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (b : I → ℝ) : Set (ι → ℝ) :=
  { f | ∀ μ : I, (∑ i : ι, ω μ i * f i) - b μ ≤ 0 }

@[simp, grind =]
lemma mem_hPolytope_iff {I ι : Type*} [Fintype ι] {ω : I → (ι → ℝ)} {b : I → ℝ} {f : ι → ℝ} :
    f ∈ hPolytope ω b ↔ ∀ μ : I, (∑ i : ι, ω μ i * f i) - b μ ≤ 0 := Iff.rfl

/-- The active index set $I_{\vec{f}} = \{ \mu \in I \mid \langle \vec{\omega}_\mu, \vec{f} \rangle
- b_\mu = 0 \}$ (Appendix 1, Theorem 12). -/
def activeIndexSet {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (b : I → ℝ) (f : ι → ℝ) : Set I :=
  { μ : I | (∑ i : ι, ω μ i * f i) - b μ = 0 }

@[simp, grind =]
lemma mem_activeIndexSet_iff {I ι : Type*} [Fintype ι] {ω : I → (ι → ℝ)} {b : I → ℝ}
    {f : ι → ℝ} {μ : I} :
    μ ∈ activeIndexSet ω b f ↔ (∑ i : ι, ω μ i * f i) - b μ = 0 := Iff.rfl

/-- The negative dot-product dual functional $u \mapsto -\langle \vec{\omega}_\mu, u \rangle$
identifying `hPolytope ω b` with `TauCeti.polyhedron`. -/
def hDual {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (μ : I) : Module.Dual ℝ (ι → ℝ) where
  toFun u := -∑ i : ι, ω μ i * u i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib, add_comm]
  map_smul' c u := by simp [mul_left_comm, ← Finset.mul_sum]

@[simp, grind =]
lemma hDual_apply {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (μ : I) (u : ι → ℝ) :
    hDual ω μ u = -∑ i : ι, ω μ i * u i := rfl

/-- Identification of `hPolytope ω b` with `TauCeti.polyhedron (hDual ω) (-b)`. -/
lemma hPolytope_eq_polyhedron {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (b : I → ℝ) :
    hPolytope ω b = TauCeti.polyhedron (hDual ω) (-b) := by
  ext f
  simp only [mem_hPolytope_iff, TauCeti.mem_polyhedron, hDual_apply, Pi.neg_apply]
  refine forall_congr' (fun μ ↦ ?_)
  constructor <;> intro h <;> linarith

/-- Identification of `activeIndexSet ω b f` with `TauCeti.activeSet (hDual ω) (-b) f`. -/
lemma activeIndexSet_eq_activeSet {I ι : Type*} [Fintype ι]
    (ω : I → (ι → ℝ)) (b : I → ℝ) (f : ι → ℝ) :
    activeIndexSet ω b f = TauCeti.activeSet (hDual ω) (-b) f := by
  ext μ
  simp only [mem_activeIndexSet_iff, TauCeti.mem_activeSet, hDual_apply, Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- Every H-polytope `hPolytope ω b` is convex. -/
theorem convex_hPolytope {I ι : Type*} [Fintype ι] (ω : I → (ι → ℝ)) (b : I → ℝ) :
    Convex ℝ (hPolytope ω b) := by
  rw [hPolytope_eq_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Every finite H-polytope `hPolytope ω b` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_hPolytope {I ι : Type*} [Finite I] [Fintype ι]
    (ω : I → (ι → ℝ)) (b : I → ℝ) :
    TauCeti.IsConvexPolyhedron (hPolytope ω b) := by
  let g : I → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun μ ↦
    { toAffineMap :=
        { toFun := fun f ↦ (∑ i : ι, ω μ i * f i) - b μ
          linear := -hDual ω μ
          map_vadd' := fun p v ↦ by
            simp only [vadd_eq_add, LinearMap.neg_apply, hDual_apply, neg_neg, Pi.add_apply,
              mul_add, Finset.sum_add_distrib]
            ring }
      cont := by fun_prop }
  change TauCeti.IsConvexPolyhedron { f : ι → ℝ | ∀ μ : I, g μ f ≤ 0 }
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma exists_nonzero_ortho_of_ne_top {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (ι → ℝ)) (hK : K ≠ ⊤) :
    ∃ g : ι → ℝ, g ≠ 0 ∧ ∀ u ∈ K, ∑ i : ι, u i * g i = 0 := by
  classical
  have hnot_top : ¬ ⊤ ≤ K := fun h ↦ hK (top_unique h)
  obtain ⟨v, _, hvK⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_top
  have hqv : K.mkQ v ≠ 0 := by
    rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hvK
  let B := Module.Basis.ofVectorSpace ℝ ((ι → ℝ) ⧸ K)
  have hrepr : B.repr (K.mkQ v) ≠ 0 := fun h ↦ hqv (B.repr.injective (by rw [h, map_zero]))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.1 hrepr
  let ψ : ((ι → ℝ) ⧸ K) →ₗ[ℝ] ℝ := B.coord idx
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ := ψ.comp K.mkQ
  let g : ι → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ u : ι → ℝ, ∑ i : ι, u i * g i = φ u := fun u ↦ by
    have hu : (∑ i : ι, u i • Pi.single i (1 : ℝ)) = u := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [← hu, map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul, smul_eq_mul])
  refine ⟨g, fun hg0 ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 : ∑ i : ι, v i * g i = 0 := by simp [hg0]
    rw [hφ_eq v] at h1
    exact hidx h1
  · rw [hφ_eq u]
    change ψ (K.mkQ u) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 hu, map_zero]

/-- **Theorem 12** (Appendix 1): a point $\vec{f}$ in the
H-polytope $P = \{ \vec{f} \in \mathbb{R}^\iota \mid \forall \mu \in I,\, \langle \vec{\omega}_\mu,
\vec{f} \rangle - b_\mu \le 0 \}$ is an extreme point (vertex) of $P$ if and only if the active
constraint normals $\{ \vec{\omega}_\mu \}_{\mu \in I_{\vec{f}}}$ span $\mathbb{R}^\iota$. -/
theorem mem_extremePoints_hPolytope_iff_span_activeIndexSet_eq_top
    {I ι : Type*} [Finite I] [Fintype ι]
    (ω : I → (ι → ℝ)) (b : I → ℝ) {f : ι → ℝ} (hf : f ∈ hPolytope ω b) :
    f ∈ (hPolytope ω b).extremePoints ℝ ↔
      Submodule.span ℝ (ω '' activeIndexSet ω b f) = ⊤ := by
  rw [hPolytope_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff,
    ← activeIndexSet_eq_activeSet, ← hPolytope_eq_polyhedron]
  refine ⟨fun ⟨_, hker⟩ ↦ ?_, fun hspan ↦ ⟨hf, fun g hg ↦ ?_⟩⟩
  · by_contra hne
    obtain ⟨g, hg_ne, hg_ortho⟩ :=
      exists_nonzero_ortho_of_ne_top (Submodule.span ℝ (ω '' activeIndexSet ω b f)) hne
    exact hg_ne (hker g fun μ hμ ↦ by
      simpa [hDual_apply] using hg_ortho (ω μ) (Submodule.subset_span ⟨μ, hμ, rfl⟩))
  · let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ i : ι, u i * g i
        map_add' := fun u v ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
    have hle_ker : Submodule.span ℝ (ω '' activeIndexSet ω b f) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro u ⟨μ, hμ, rfl⟩
      simpa [L, hDual_apply] using hg μ hμ
    rw [hspan] at hle_ker
    have hself : L g = 0 := hle_ker Submodule.mem_top
    change ∑ i : ι, g i * g i = 0 at hself
    have hterm_zero : ∀ i : ι, g i * g i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (g j))).1 hself i
        (Finset.mem_univ i)
    ext i
    exact mul_self_eq_zero.1 (hterm_zero i)

/-! ### State Polytopes: Polyhedrality, Convexity, and Binary Extremality -/

lemma mem_extremePoints_of_subset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A B : Set E} (hAB : A ⊆ B) {x : E} (hxA : x ∈ A) (hxB : x ∈ B.extremePoints ℝ) :
    x ∈ A.extremePoints ℝ :=
  mem_extremePoints.2 ⟨hxA, fun y₁ hy₁ y₂ hy₂ hseg ↦
    (mem_extremePoints.1 hxB).2 y₁ (hAB hy₁) y₂ (hAB hy₂) hseg⟩

namespace OperationalSetup

private noncomputable def coordDiffAffine {S : OperationalSetup} (c : ℝ)
    (u : S.StateIdx) (s : ℝ) : S.StateVec →ᴬ[ℝ] ℝ :=
  let L : S.StateVec →ₗ[ℝ] ℝ := c • LinearMap.proj u
  { toAffineMap :=
      { toFun := fun f ↦ c * f u + s
        linear := L
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.proj_apply, L, smul_eq_mul,
            Pi.add_apply]
          ring }
    cont := by fun_prop }

private noncomputable def pairDiffAffine {S : OperationalSetup} (u v : S.StateIdx) :
    S.StateVec →ᴬ[ℝ] ℝ :=
  { toAffineMap :=
      { toFun := fun f ↦ f u - f v
        linear :=
          { toFun := fun f ↦ f u - f v
            map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c f ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_vadd' := fun p q ↦ by
          simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
    cont := by fun_prop }

private noncomputable def sumSubOneAffine {S : OperationalSetup} {ι : Type*} (t : Finset ι)
    (g : ι → S.StateIdx) (c : ℝ) : S.StateVec →ᴬ[ℝ] ℝ :=
  let L : S.StateVec →ₗ[ℝ] ℝ := c • ∑ i ∈ t, LinearMap.proj (g i)
  { toAffineMap :=
      { toFun := fun f ↦ c * (∑ i ∈ t, f (g i) - 1)
        linear := L
        map_vadd' := fun p q ↦ by
          simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
            L, smul_eq_mul, Pi.add_apply, Finset.sum_add_distrib]
          ring }
    cont := by fun_prop }

/-- The polytope $l(M, S)$ (`lPolytope`) is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_lPolytope (S : OperationalSetup) :
    TauCeti.IsConvexPolyhedron S.lPolytope := by
  let p1 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun x : S.OutcomeIdx ↦ coordDiffAffine (-1) (Sum.inl x) 0)
  let p2 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun x : S.OutcomeIdx ↦ coordDiffAffine 1 (Sum.inl x) (-1))
  let p3 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun s : S.possibleOutcomeConj ↦ coordDiffAffine (-1) (Sum.inr s) 0)
  let p4 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun q : { q : S.possibleOutcomeConj × S.OutcomeIdx // q.2 ∈ q.1.1 ∧ q.1.1.card = 2 } ↦
      pairDiffAffine (Sum.inr q.1.1) (Sum.inl q.1.2))
  let p5 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun q : { q : S.possibleOutcomeConj × S.possibleOutcomeConj //
        q.2.1 ⊆ q.1.1 ∧ q.2.1.card + 1 = q.1.1.card } ↦
      pairDiffAffine (Sum.inr q.1.1) (Sum.inr q.1.2))
  have hinter : S.lPolytope =
      ({ f : S.StateVec | ∀ x : S.OutcomeIdx, coordDiffAffine (-1) (Sum.inl x) 0 f ≤ 0 } ∩
       { f : S.StateVec | ∀ x : S.OutcomeIdx, coordDiffAffine 1 (Sum.inl x) (-1) f ≤ 0 }) ∩
      ({ f : S.StateVec | ∀ s : S.possibleOutcomeConj,
        coordDiffAffine (-1) (Sum.inr s) 0 f ≤ 0 } ∩
       ({ f : S.StateVec |
          ∀ q : { q : S.possibleOutcomeConj × S.OutcomeIdx // q.2 ∈ q.1.1 ∧ q.1.1.card = 2 },
            pairDiffAffine (Sum.inr q.1.1) (Sum.inl q.1.2) f ≤ 0 } ∩
        { f : S.StateVec |
          ∀ q : { q : S.possibleOutcomeConj × S.possibleOutcomeConj //
              q.2.1 ⊆ q.1.1 ∧ q.2.1.card + 1 = q.1.1.card },
            pairDiffAffine (Sum.inr q.1.1) (Sum.inr q.1.2) f ≤ 0 })) := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_lPolytope_iff, SubconjMono_def,
      coordDiffAffine, pairDiffAffine, ContinuousAffineMap.coe_mk, AffineMap.coe_mk]
    constructor
    · rintro ⟨hx, hs, h1, h2⟩
      refine ⟨⟨fun x ↦ by linarith [(hx x).1], fun x ↦ by linarith [(hx x).2]⟩,
        ⟨fun s ↦ by linarith [hs s], fun q ↦ by linarith [h1 q.1.1 q.1.2 q.2.1 q.2.2],
          fun q ↦ by linarith [h2 q.1.1 q.1.2 q.2.1 q.2.2]⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hs, h1, h2⟩⟩
      refine ⟨fun x ↦ ⟨by linarith [hx1 x], by linarith [hx2 x]⟩, fun s ↦ by linarith [hs s],
        fun s x hx' hc ↦ ?_, fun s s' hsub hc ↦ ?_⟩
      · have h := h1 ⟨(s, x), hx', hc⟩; dsimp only at h; linarith
      · have h := h2 ⟨(s, s'), hsub, hc⟩; dsimp only at h; linarith
  rw [hinter]
  exact (p1.inter p2).inter (p3.inter (p4.inter p5))

/-- The state polytope $\varphi(M, S)$ (`phiPolytope`) is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_phiPolytope (S : OperationalSetup) :
    TauCeti.IsConvexPolyhedron S.phiPolytope := by
  let q1 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun r : Fin S.numMeas ↦
      sumSubOneAffine Finset.univ (fun i : Fin (S.numOutcomes r) ↦ Sum.inl ⟨r, i⟩) 1)
  let q2 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun r : Fin S.numMeas ↦
      sumSubOneAffine Finset.univ (fun i : Fin (S.numOutcomes r) ↦ Sum.inl ⟨r, i⟩) (-1))
  let q3 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun P : { P : Finset (Fin S.numMeas) // P ∈ S.possibleMeas } ↦
      sumSubOneAffine (Finset.univ.filter (fun s : S.possibleOutcomeConj ↦
        s.1 ∈ S.fiberOutcomeConj P.1)) Sum.inr 1)
  let q4 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun P : { P : Finset (Fin S.numMeas) // P ∈ S.possibleMeas } ↦
      sumSubOneAffine (Finset.univ.filter (fun s : S.possibleOutcomeConj ↦
        s.1 ∈ S.fiberOutcomeConj P.1)) Sum.inr (-1))
  let q5 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun s : { s : S.possibleOutcomeConj // s.1 ∈ S.conflictConj } ↦
      coordDiffAffine 1 (Sum.inr s.1) 0)
  let q6 := TauCeti.isConvexPolyhedron_setOf_forall
    (fun s : { s : S.possibleOutcomeConj // s.1 ∈ S.conflictConj } ↦
      coordDiffAffine (-1) (Sum.inr s.1) 0)
  have hinter : S.phiPolytope = S.lPolytope ∩
      (({ f : S.StateVec | ∀ r : Fin S.numMeas,
          sumSubOneAffine Finset.univ (fun i : Fin (S.numOutcomes r) ↦ Sum.inl ⟨r, i⟩) 1 f ≤ 0 } ∩
        { f : S.StateVec | ∀ r : Fin S.numMeas,
          sumSubOneAffine Finset.univ (fun i : Fin (S.numOutcomes r) ↦ Sum.inl ⟨r, i⟩) (-1)
            f ≤ 0 }) ∩
       (({ f : S.StateVec | ∀ P : { P : Finset (Fin S.numMeas) // P ∈ S.possibleMeas },
            sumSubOneAffine (Finset.univ.filter (fun s : S.possibleOutcomeConj ↦
              s.1 ∈ S.fiberOutcomeConj P.1)) Sum.inr 1 f ≤ 0 } ∩
         { f : S.StateVec | ∀ P : { P : Finset (Fin S.numMeas) // P ∈ S.possibleMeas },
            sumSubOneAffine (Finset.univ.filter (fun s : S.possibleOutcomeConj ↦
              s.1 ∈ S.fiberOutcomeConj P.1)) Sum.inr (-1) f ≤ 0 }) ∩
        ({ f : S.StateVec | ∀ s : { s : S.possibleOutcomeConj // s.1 ∈ S.conflictConj },
            coordDiffAffine 1 (Sum.inr s.1) 0 f ≤ 0 } ∩
         { f : S.StateVec | ∀ s : { s : S.possibleOutcomeConj // s.1 ∈ S.conflictConj },
            coordDiffAffine (-1) (Sum.inr s.1) 0 f ≤ 0 }))) := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_phiPolytope_iff, sumSubOneAffine,
      coordDiffAffine, ContinuousAffineMap.coe_mk, AffineMap.coe_mk]
    constructor
    · rintro ⟨hl, h1, h2, h3⟩
      refine ⟨hl, ⟨fun r ↦ by linarith [h1 r], fun r ↦ by linarith [h1 r]⟩,
        ⟨⟨fun P ↦ by linarith [h2 P.1 P.2], fun P ↦ by linarith [h2 P.1 P.2]⟩,
         ⟨fun s ↦ by linarith [h3 s.1 s.2], fun s ↦ by linarith [h3 s.1 s.2]⟩⟩⟩
    · rintro ⟨hl, ⟨h1a, h1b⟩, ⟨⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩⟩
      refine ⟨hl, fun r ↦ by linarith [h1a r, h1b r], fun P hP ↦ ?_, fun s hs ↦ ?_⟩
      · have ha := h2a ⟨P, hP⟩; have hb := h2b ⟨P, hP⟩; dsimp only at ha hb; linarith
      · have ha := h3a ⟨s, hs⟩; have hb := h3b ⟨s, hs⟩; dsimp only at ha hb; linarith
  rw [hinter]
  exact S.isConvexPolyhedron_lPolytope.inter
    ((q1.inter q2).inter ((q3.inter q4).inter (q5.inter q6)))

/-- The polytope $l(M, S)$ (`lPolytope`) is convex. -/
theorem convex_lPolytope (S : OperationalSetup) : Convex ℝ S.lPolytope :=
  S.isConvexPolyhedron_lPolytope.convex

/-- The state polytope $\varphi(M, S)$ (`phiPolytope`) is convex. -/
theorem convex_phiPolytope (S : OperationalSetup) : Convex ℝ S.phiPolytope :=
  S.isConvexPolyhedron_phiPolytope.convex

/-- Every coordinate of a vector $f \in l(M, S)$ lies in $[0, 1]$. -/
lemma mem_Icc_of_mem_lPolytope {S : OperationalSetup} {f : S.StateVec}
    (hf : f ∈ S.lPolytope) (idx : S.StateIdx) :
    0 ≤ f idx ∧ f idx ≤ 1 := by
  rw [mem_lPolytope_iff] at hf
  rcases idx with x | s
  · exact hf.1 x
  · refine ⟨hf.2.1 s, ?_⟩
    have hcard : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < s.1.card)
    exact le_trans (hf.2.2.le_single s hx) (hf.1 x).2

/-- Every $\{0, 1\}$-valued vector in $l(M, S)$ is an extreme point of $l(M, S)$. -/
theorem mem_extremePoints_lPolytope_of_isBinaryVec {S : OperationalSetup} {f : S.StateVec}
    (hf : f ∈ S.lPolytope) (hbin : S.IsBinaryVec f) :
    f ∈ S.lPolytope.extremePoints ℝ := by
  rw [IsBinaryVec_def] at hbin
  rw [mem_extremePoints]
  refine ⟨hf, fun f₁ hf₁ f₂ hf₂ ⟨a, c, ha, hc, hac, hcomb⟩ ↦ ?_⟩
  have h1 : f₁ = f := by
    ext idx
    have hb₁ := S.mem_Icc_of_mem_lPolytope hf₁ idx
    have hb₂ := S.mem_Icc_of_mem_lPolytope hf₂ idx
    have hci := congr_fun hcomb idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
    rcases hbin idx with hf0 | hf1
    · rw [hf0] at hci ⊢
      have hc_nonneg : 0 ≤ c * f₂ idx := mul_nonneg (le_of_lt hc) hb₂.1
      have hf₁_le : f₁ idx ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : 0 < a * f₁ idx := mul_pos ha hpos
        linarith
      linarith
    · rw [hf1] at hci ⊢
      have hc_le : c * f₂ idx ≤ c := by
        have := mul_le_mul_of_nonneg_left hb₂.2 (le_of_lt hc); linarith
      have hf₁_ge : 1 ≤ f₁ idx := by
        by_contra hlt
        push Not at hlt
        have : a * f₁ idx < a * 1 := mul_lt_mul_of_pos_left hlt ha
        linarith
      linarith
  subst h1
  refine ⟨rfl, ?_⟩
  ext idx
  have hci := congr_fun hcomb idx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  have hdiff : c * (f₂ idx - f₁ idx) = 0 := by
    have : a * f₁ idx + c * f₂ idx = (a + c) * f₁ idx := by rw [hac, one_mul, hci]
    linarith
  have h0 : f₂ idx - f₁ idx = 0 := (mul_eq_zero.1 hdiff).resolve_left (ne_of_gt hc)
  linarith

/-- Forward direction of **Lemma 4** (Section 3.1): every
$\{0, 1\}$-valued vector in $\varphi(M, S)$ is an extreme point (vertex) of $\varphi(M, S)$. -/
theorem mem_extremePoints_phiPolytope_of_mem_binaryVertices {S : OperationalSetup}
    {f : S.StateVec} (hf : f ∈ S.binaryVertices) :
    f ∈ S.phiPolytope.extremePoints ℝ := by
  obtain ⟨hf_phi, hbin⟩ := mem_binaryVertices_iff.1 hf
  exact mem_extremePoints_of_subset S.phiPolytope_subset_lPolytope hf_phi
    (S.mem_extremePoints_lPolytope_of_isBinaryVec (mem_phiPolytope_iff.1 hf_phi).1 hbin)

end OperationalSetup

end Papers.arxiv_2309_01928
