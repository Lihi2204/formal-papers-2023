module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Maps.Basic
public import Papers.arxiv_2302_14125.AffineFaces

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Line Arrangement Topology and Exact Edge-Count Bridge for $K^*_s$

Defines purely topological projective faces (`ProjFace`), projective edges (`ProjEdge`), and
projective face edge counts (`projFaceEdgeCount`) on `ℙ ℝ (Fin 3 → ℝ)`, constructs
`projDualKochArrangement ε s` and the affine chart embedding `affinePlaneEmbed`, and proves clopen
component characterizations and the exact closure-incidence edge-count bridge
`projFaceEdgeCount_projCell_eq`.

## Main declarations

- `Papers.arxiv_2302_14125.ProjFace`
- `Papers.arxiv_2302_14125.ProjEdge`
- `Papers.arxiv_2302_14125.projFaceEdgeCount`
- `Papers.arxiv_2302_14125.projDualKochArrangement`
- `Papers.arxiv_2302_14125.canonicalProjDualKochArrangement`
- `Papers.arxiv_2302_14125.affinePlaneEmbed`
- `Papers.arxiv_2302_14125.affinePlaneEmbed_mem_projDualLine_iff`
- `Papers.arxiv_2302_14125.projFaceEdgeCount_projCell_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", , lines 266–273).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2302_14125
open HyperplaneArrangement Set Topology
open scoped LinearAlgebra.Projectivization

/-! ### 1. Purely topological projective faces, edges, and edge counts on `ℙ ℝ (Fin 3 → ℝ)` -/
/-- Complement $\mathbb{P}^2(\mathbb{R}) \setminus \bigcup_{L \in \mathcal{A}} L$ of a finite
family $\mathcal{A}$ of projective subspaces in `ℙ ℝ (Fin 3 → ℝ)`. -/
def projComplement (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    Set (ℙ ℝ (Fin 3 → ℝ)) := {p | ∀ L ∈ 𝒜, p ∉ L}
lemma projComplement_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    projComplement 𝒜 = {p | ∀ L ∈ 𝒜, p ∉ L} := rfl
@[simp] lemma mem_projComplement_iff {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {p : ℙ ℝ (Fin 3 → ℝ)} : p ∈ projComplement 𝒜 ↔ ∀ L ∈ 𝒜, p ∉ L := Iff.rfl
/-- A subset $R \subseteq \mathbb{P}^2(\mathbb{R})$ is a topological projective 2D face of
$\mathcal{A}$ if it is nonempty and equals a connected component of `projComplement 𝒜`. -/
def IsProjFace (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (R : Set (ℙ ℝ (Fin 3 → ℝ))) : Prop :=
  R.Nonempty ∧ ∃ x ∈ projComplement 𝒜, R = connectedComponentIn (projComplement 𝒜) x
lemma isProjFace_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (R : Set (ℙ ℝ (Fin 3 → ℝ))) : IsProjFace 𝒜 R ↔
      R.Nonempty ∧ ∃ x ∈ projComplement 𝒜, R = connectedComponentIn (projComplement 𝒜) x := Iff.rfl
/-- The type of topological projective 2D faces of $\mathcal{A}$ in `ℙ ℝ (Fin 3 → ℝ)`. -/
def ProjFace (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : Type :=
  {R : Set (ℙ ℝ (Fin 3 → ℝ)) // IsProjFace 𝒜 R}
@[ext] lemma ProjFace.ext {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {R₁ R₂ : ProjFace 𝒜} (h : R₁.1 = R₂.1) : R₁ = R₂ := Subtype.ext h
/-- The open locus $L \setminus \bigcup_{L' \in \mathcal{A} \setminus \{L\}} L'$ of points on $L$
lying on no other member of $\mathcal{A}$. -/
def projLineOpenLocus (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | p ∈ L ∧ ∀ L' ∈ 𝒜, L' ≠ L → p ∉ L'}
lemma projLineOpenLocus_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) :
    projLineOpenLocus 𝒜 L = {p | p ∈ L ∧ ∀ L' ∈ 𝒜, L' ≠ L → p ∉ L'} := rfl
@[simp] lemma mem_projLineOpenLocus_iff {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ projLineOpenLocus 𝒜 L ↔ p ∈ L ∧ ∀ L' ∈ 𝒜, L' ≠ L → p ∉ L' := Iff.rfl
/-- A subset $E \subseteq \mathbb{P}^2(\mathbb{R})$ is a topological projective 1D edge of
$\mathcal{A}$ if it is nonempty and equals a connected component of `projLineOpenLocus 𝒜 L` for
some $L \in \mathcal{A}$. -/
def IsProjEdge (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (E : Set (ℙ ℝ (Fin 3 → ℝ))) : Prop :=
  E.Nonempty ∧
    ∃ L ∈ 𝒜, ∃ x ∈ projLineOpenLocus 𝒜 L, E = connectedComponentIn (projLineOpenLocus 𝒜 L) x
lemma isProjEdge_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (E : Set (ℙ ℝ (Fin 3 → ℝ))) : IsProjEdge 𝒜 E ↔ E.Nonempty ∧
      ∃ L ∈ 𝒜, ∃ x ∈ projLineOpenLocus 𝒜 L, E = connectedComponentIn (projLineOpenLocus 𝒜 L) x :=
  Iff.rfl
/-- The type of topological projective 1D edges of $\mathcal{A}$ in `ℙ ℝ (Fin 3 → ℝ)`. -/
def ProjEdge (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : Type :=
  {E : Set (ℙ ℝ (Fin 3 → ℝ)) // IsProjEdge 𝒜 E}
@[ext] lemma ProjEdge.ext {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {E₁ E₂ : ProjEdge 𝒜} (h : E₁.1 = E₂.1) : E₁ = E₂ := Subtype.ext h
/-- Topological edge count of $R \in \mathrm{ProjFace}(\mathcal{A})$, equal to the number of
projective edges $E \in \mathrm{ProjEdge}(\mathcal{A})$ contained in $\overline{R}$. -/
noncomputable def projFaceEdgeCount (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (R : ProjFace 𝒜) : ℕ := {E : ProjEdge 𝒜 | E.1 ⊆ closure R.1}.ncard
lemma projFaceEdgeCount_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (R : ProjFace 𝒜) : projFaceEdgeCount 𝒜 R = {E : ProjEdge 𝒜 | E.1 ⊆ closure R.1}.ncard := rfl

/-! ### 2. Homogenized dual Koch arrangement `projDualKochArrangement` in `ℙ ℝ (Fin 3 → ℝ)` -/
private def mkVec3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]
@[simp] private lemma mkVec3_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl
@[simp] private lemma mkVec3_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl
@[simp] private lemma mkVec3_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl
/-- Homogenized linear form $v \mapsto v_1 - a_i v_0 + b_i v_2$ on $\mathbb{R}^3$ for dual line
$y = a_i x - b_i$ of $K_s$. -/
noncomputable def homogenizedKochForm (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (1 : Fin 3) - kochPoint ε s i 0 • LinearMap.proj (R := ℝ) (0 : Fin 3) +
    kochPoint ε s i 1 • LinearMap.proj (R := ℝ) (2 : Fin 3)
@[simp] lemma homogenizedKochForm_apply (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (v : Fin 3 → ℝ) :
    homogenizedKochForm ε s i v = v 1 - kochPoint ε s i 0 * v 0 + kochPoint ε s i 1 * v 2 := by
  simp [homogenizedKochForm, smul_eq_mul]
/-- Central hyperplane arrangement in $\mathbb{R}^3$ given by `(homogenizedKochForm ε s i, 0)`. -/
noncomputable def homogenizedKochArrangement (ε : ℕ → ℝ) (s : ℕ) :
    KochIndex s → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun i ↦ (homogenizedKochForm ε s i, 0)
@[simp] lemma eval_homogenizedKochArrangement (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s)
    (v : Fin 3 → ℝ) : eval (homogenizedKochArrangement ε s i) v =
      v 1 - kochPoint ε s i 0 * v 0 + kochPoint ε s i 1 * v 2 := by
  simp [homogenizedKochArrangement]
/-- Projective dual line $L_i = \mathbb{P}(\ker H_i) \subseteq \mathbb{P}^2(\mathbb{R})$. -/
noncomputable def projDualLine (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    Projectivization.Subspace ℝ (Fin 3 → ℝ) :=
  (LinearMap.ker (homogenizedKochForm ε s i)).projectivization
@[simp] lemma submodule_projDualLine (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    (projDualLine ε s i).submodule = LinearMap.ker (homogenizedKochForm ε s i) := by
  simp [projDualLine]
@[simp] lemma mk_mem_projDualLine_iff (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ projDualLine ε s i ↔ homogenizedKochForm ε s i v = 0 := by
  simp [projDualLine, LinearMap.mem_ker]
/-- Projective line arrangement $\mathcal{A}_s \subseteq \mathbb{P}^2(\mathbb{R})$ obtained from
the dual Koch arrangement $K^*_s$ under flatness schedule $\varepsilon$. -/
noncomputable def projDualKochArrangement (ε : ℕ → ℝ) (s : ℕ) :
    Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
  classical exact Finset.univ.image (projDualLine ε s)
/-- Canonical projective dual Koch arrangement $\mathcal{A}_s$ under `defaultKochSchedule`. -/
noncomputable def canonicalProjDualKochArrangement (s : ℕ) :
    Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) :=
  projDualKochArrangement defaultKochSchedule s
lemma canonicalProjDualKochArrangement_def (s : ℕ) :
    canonicalProjDualKochArrangement s = projDualKochArrangement defaultKochSchedule s := rfl
@[simp] lemma mem_projDualKochArrangement_iff {ε : ℕ → ℝ} {s : ℕ}
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} :
    L ∈ projDualKochArrangement ε s ↔ ∃ i : KochIndex s, projDualLine ε s i = L := by
  classical simp [projDualKochArrangement]
/-- Every projective dual line `projDualLine ε s i` has underlying $\mathbb{R}$-dimension $2$. -/
theorem finrank_submodule_projDualLine (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    Module.finrank ℝ (projDualLine ε s i).submodule = 2 := by
  rw [submodule_projDualLine]
  have hsurj : LinearMap.range (homogenizedKochForm ε s i) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦ ⟨mkVec3 0 c 0, by simp⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (homogenizedKochForm ε s i)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn; omega
/-- `projDualKochArrangement ε s` is a valid projective line arrangement in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isProjectiveLineArrangement_projDualKochArrangement (ε : ℕ → ℝ) (s : ℕ) :
    Projectivization.IsProjectiveLineArrangement (projDualKochArrangement ε s) := by
  rw [Projectivization.isProjectiveLineArrangement_iff]; rintro L hL
  obtain ⟨i, rfl⟩ := mem_projDualKochArrangement_iff.mp hL
  exact finrank_submodule_projDualLine ε s i
/-- `canonicalProjDualKochArrangement s` is a projective line arrangement in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isProjectiveLineArrangement_canonicalProjDualKochArrangement (s : ℕ) :
    Projectivization.IsProjectiveLineArrangement (canonicalProjDualKochArrangement s) :=
  isProjectiveLineArrangement_projDualKochArrangement defaultKochSchedule s
/-- Distinct Koch indices determine distinct projective dual lines ($s \ge 1$). -/
theorem projDualLine_injective {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) : Function.Injective (projDualLine ε s) := by
  intro i j hij
  have hker : LinearMap.ker (homogenizedKochForm ε s i) =
      LinearMap.ker (homogenizedKochForm ε s j) := by
    simpa [submodule_projDualLine] using congrArg Projectivization.Subspace.submodule hij
  have h1 : mkVec3 0 (-kochPoint ε s i 1) 1 ∈ LinearMap.ker (homogenizedKochForm ε s j) := by
    rw [← hker, LinearMap.mem_ker]; simp
  have h2 : mkVec3 1 (kochPoint ε s i 0 - kochPoint ε s i 1) 1 ∈
      LinearMap.ker (homogenizedKochForm ε s j) := by rw [← hker, LinearMap.mem_ker]; simp
  rw [LinearMap.mem_ker] at h1 h2; simp at h1 h2
  exact (strictMono_kochPoint_x hs hflat).injective (by linarith)
/-- `projDualKochArrangement ε s` has $2^s + 1$ lines for $s \ge 1$ under sufficient flatness. -/
theorem card_projDualKochArrangement {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) : (projDualKochArrangement ε s).card = 2 ^ s + 1 := by
  classical
  change (Finset.univ.image (projDualLine ε s)).card = 2 ^ s + 1
  rw [Finset.card_image_of_injective _ (projDualLine_injective hs hflat), Finset.card_univ,
    card_kochIndex hs]
/-- `canonicalProjDualKochArrangement s` has $2^s + 1$ lines for $s \ge 1$. -/
theorem card_canonicalProjDualKochArrangement {s : ℕ} (hs : 1 ≤ s) :
    (canonicalProjDualKochArrangement s).card = 2 ^ s + 1 :=
  card_projDualKochArrangement hs (isSufficientlyFlat_defaultKochSchedule s)

/-- Standard affine-chart embedding $(x, y) \mapsto [x : y : 1]$ of `EuclideanSpace ℝ (Fin 2)` into
the real projective plane `ℙ ℝ (Fin 3 → ℝ)`. -/
noncomputable def affinePlaneEmbed (q : EuclideanSpace ℝ (Fin 2)) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.affineEmbed (q 0, q 1)

/-- `affinePlaneEmbed` is injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem affinePlaneEmbed_injective : Function.Injective affinePlaneEmbed := by
  intro p q hpq
  rw [affinePlaneEmbed, affinePlaneEmbed, Projectivization.affineEmbed_def,
    Projectivization.affineEmbed_def, Projectivization.mk_eq_mk_iff'] at hpq
  obtain ⟨c, hc⟩ := hpq
  have hc1 : c = 1 := by simpa using congr_fun hc 2
  subst hc1
  exact point2_ext (by simpa using (congr_fun hc 0).symm) (by simpa using (congr_fun hc 1).symm)

/-- Under `affinePlaneEmbed`, a planar point $q \in \mathbb{R}^2$ lies on `projDualLine ε s i` if
and only if $q$ lies on the $i$-th affine dual line (`eval (dualKochArrangement ε s i) q = 0`). -/
@[simp]
theorem affinePlaneEmbed_mem_projDualLine_iff (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneEmbed q ∈ projDualLine ε s i ↔ eval (dualKochArrangement ε s i) q = 0 := by
  rw [affinePlaneEmbed, Projectivization.affineEmbed_def, mk_mem_projDualLine_iff,
    homogenizedKochForm_apply, eval_dualKochArrangement]
  simp

/-! ### 3. Projective cells, clopen component characterizations, and exact edge counts -/
/-- Projective cell $\pi(\{v \ne 0 \mid \mathrm{signVector}_H(v) = \sigma\}) \subseteq
\mathbb{P}^2(\mathbb{R})$ associated with a sign vector $\sigma$. -/
noncomputable def projCell (ε : ℕ → ℝ) (s : ℕ) (σ : KochIndex s → SignType) :
    Set (ℙ ℝ (Fin 3 → ℝ)) :=
  Projectivization.mk' ℝ ''
    {v : {v : Fin 3 → ℝ // v ≠ 0} | v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ}
lemma projCell_def (ε : ℕ → ℝ) (s : ℕ) (σ : KochIndex s → SignType) :
    projCell ε s σ = Projectivization.mk' ℝ ''
      {v : {v : Fin 3 → ℝ // v ≠ 0} | v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ} := rfl
/-- A sign vector $\tau$ is a wall sign vector on line $i$ if $\tau(i) = 0$ and $\tau(m) \ne 0$ for
all $m \ne i$. -/
def IsWallSignVector {s : ℕ} (i : KochIndex s) (τ : KochIndex s → SignType) : Prop :=
  τ i = 0 ∧ ∀ m : KochIndex s, m ≠ i → τ m ≠ 0
lemma isWallSignVector_def {s : ℕ} (i : KochIndex s) (τ : KochIndex s → SignType) :
    IsWallSignVector i τ ↔ τ i = 0 ∧ ∀ m : KochIndex s, m ≠ i → τ m ≠ 0 := Iff.rfl
private lemma wallSign_self {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) :
    wallSign σ i i = 0 := Function.update_self i 0 σ
private lemma wallSign_of_ne {s : ℕ} (σ : KochIndex s → SignType) {i m : KochIndex s}
    (hmi : m ≠ i) : wallSign σ i m = σ m := Function.update_of_ne hmi 0 σ
private lemma wallSign_neg_eq {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) :
    wallSign (-σ) i = -wallSign σ i := by
  funext m; by_cases hmi : m = i
  · subst hmi; simp [Pi.neg_apply, wallSign_self]
  · simp [Pi.neg_apply, wallSign_of_ne _ hmi]
private lemma isWallSignVector_wallSign {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) (i : KochIndex s) : IsWallSignVector i (wallSign σ i) :=
  ⟨wallSign_self σ i, fun m hmi ↦ by rw [wallSign_of_ne σ hmi]; exact hσ m⟩
private lemma signType_eq_one_or_neg_one {c : SignType} (hc : c ≠ 0) : c = 1 ∨ c = -1 := by
  cases c with | zero => exact (hc rfl).elim | pos => exact Or.inl rfl | neg => exact Or.inr rfl
private lemma coe_signType_mul_pos_iff {c : SignType} (hc : c ≠ 0) (x : ℝ) :
    0 < (c : ℝ) * x ↔ SignType.sign x = c := by
  rcases signType_eq_one_or_neg_one hc with rfl | rfl <;>
    simp [sign_eq_one_iff, sign_eq_neg_one_iff]
private lemma sign_mul_of_pos {c x : ℝ} (hc : 0 < c) :
    SignType.sign (c * x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  exacts [by rw [sign_neg (mul_neg_of_pos_of_neg hc hx), sign_neg hx], by simp,
    by rw [sign_pos (mul_pos hc hx), sign_pos hx]]
private lemma sign_neg_real (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  exacts [by rw [sign_pos (neg_pos.mpr hx), sign_neg hx]; rfl, by simp,
    by rw [sign_neg (neg_lt_zero.mpr hx), sign_pos hx]]
private lemma sign_mul_of_neg {c x : ℝ} (hc : c < 0) :
    SignType.sign (c * x) = -SignType.sign x := by
  rw [show c * x = -((-c) * x) by ring, sign_neg_real, sign_mul_of_pos (neg_pos.mpr hc)]
private lemma eval_homogenized_smul (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (c : ℝ) (v : Fin 3 → ℝ) :
    eval (homogenizedKochArrangement ε s i) (c • v) =
      c * eval (homogenizedKochArrangement ε s i) v := by
  simp [eval_homogenizedKochArrangement, smul_eq_mul]; ring
private lemma signVector_homogenized_smul_of_pos (ε : ℕ → ℝ) (s : ℕ) {c : ℝ} (hc : 0 < c)
    (v : Fin 3 → ℝ) : signVector (homogenizedKochArrangement ε s) (c • v) =
      signVector (homogenizedKochArrangement ε s) v := by
  funext i; rw [signVector_apply, signVector_apply, eval_homogenized_smul, sign_mul_of_pos hc]
private lemma signVector_homogenized_smul_of_neg (ε : ℕ → ℝ) (s : ℕ) {c : ℝ} (hc : c < 0)
    (v : Fin 3 → ℝ) : signVector (homogenizedKochArrangement ε s) (c • v) =
      -signVector (homogenizedKochArrangement ε s) v := by
  funext i; change signVector _ (c • v) i = -(signVector _ v i)
  rw [signVector_apply, signVector_apply, eval_homogenized_smul, sign_mul_of_neg hc]
private lemma neg_mem_faceOfSign_homogenized_iff (ε : ℕ → ℝ) (s : ℕ)
    (σ : KochIndex s → SignType) (v : Fin 3 → ℝ) :
    -v ∈ faceOfSign (homogenizedKochArrangement ε s) (-σ) ↔
      v ∈ faceOfSign (homogenizedKochArrangement ε s) σ := by
  rw [mem_faceOfSign_iff, mem_faceOfSign_iff, show -v = (-1 : ℝ) • v by simp,
    signVector_homogenized_smul_of_neg ε s (by norm_num : (-1 : ℝ) < 0), neg_inj]
lemma nonempty_faceOfSign_homogenized_neg (ε : ℕ → ℝ) (s : ℕ) (σ : KochIndex s → SignType) :
    (faceOfSign (homogenizedKochArrangement ε s) (-σ)).Nonempty ↔
      (faceOfSign (homogenizedKochArrangement ε s) σ).Nonempty :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨-v, neg_neg σ ▸ (neg_mem_faceOfSign_homogenized_iff ε s (-σ) v).mpr hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨-v, (neg_mem_faceOfSign_homogenized_iff ε s σ v).mpr hv⟩⟩
private lemma zero_notMem_faceOfSign_of_ne_zero (ε : ℕ → ℝ) (s : ℕ)
    {σ : KochIndex s → SignType} (hσ : σ ≠ 0) :
    (0 : Fin 3 → ℝ) ∉ faceOfSign (homogenizedKochArrangement ε s) σ := by
  rw [mem_faceOfSign_iff, show signVector (homogenizedKochArrangement ε s) 0 = 0 by funext i; simp]
  exact Ne.symm hσ
private lemma strictSignVector_ne_zero {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) : σ ≠ 0 :=
  fun h ↦ hσ (leftEndpoint s) (congrFun h (leftEndpoint s))
private lemma wallSignVector_ne_zero {s : ℕ} {i : KochIndex s} {τ : KochIndex s → SignType}
    (hτ : IsWallSignVector i τ) : τ ≠ 0 := by
  by_cases hi : leftEndpoint s = i
  · have hne : rightEndpoint s ≠ i := fun hR ↦ by
      have h1 := congrArg Subtype.val (hi.trans hR.symm)
      simp only [coe_leftEndpoint, coe_rightEndpoint] at h1; linarith [halfPow_pos s]
    exact fun h0 ↦ hτ.2 (rightEndpoint s) hne (congrFun h0 (rightEndpoint s))
  · exact fun h0 ↦ hτ.2 (leftEndpoint s) hi (congrFun h0 (leftEndpoint s))
/-- Negating a sign vector preserves its projective cell `projCell`. -/
@[simp] theorem projCell_neg (ε : ℕ → ℝ) (s : ℕ) (σ : KochIndex s → SignType) :
    projCell ε s (-σ) = projCell ε s σ := by
  have hsub (τ : KochIndex s → SignType) : projCell ε s (-τ) ⊆ projCell ε s τ := by
    rintro _ ⟨v, hv, rfl⟩; refine ⟨⟨-v.1, neg_ne_zero.mpr v.2⟩,
      neg_neg τ ▸ (neg_mem_faceOfSign_homogenized_iff ε s (-τ) v.1).mpr hv, ?_⟩
    rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨-1, by simp⟩
  exact Subset.antisymm (hsub σ) (by simpa using hsub (-σ))
/-- Exact preimage of `projCell ε s σ` under `Projectivization.mk' ℝ`. -/
theorem preimage_mk'_projCell (ε : ℕ → ℝ) (s : ℕ) (σ : KochIndex s → SignType) :
    Projectivization.mk' ℝ ⁻¹' projCell ε s σ =
      {v : {v : Fin 3 → ℝ // v ≠ 0} |
        v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ ∨
        v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) (-σ)} := by
  ext v; refine ⟨fun ⟨w, hw, hmk⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk,
      Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk; have hc0 : c ≠ 0 := fun h0 ↦ w.2 (by rw [← hc, h0, zero_smul])
    change signVector _ v.1 = σ ∨ signVector _ v.1 = -σ
    change signVector _ w.1 = σ at hw; rw [← hc] at hw
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · rw [signVector_homogenized_smul_of_neg ε s hneg] at hw
      exact Or.inr (neg_eq_iff_eq_neg.mp hw)
    · rw [signVector_homogenized_smul_of_pos ε s hpos] at hw; exact Or.inl hw
  · exact hv.elim (fun h ↦ ⟨v, h, rfl⟩) (fun h ↦ by rw [← projCell_neg]; exact ⟨v, h, rfl⟩)
lemma nonempty_projCell_iff (ε : ℕ → ℝ) (s : ℕ) {σ : KochIndex s → SignType} (hσ : σ ≠ 0) :
    (projCell ε s σ).Nonempty ↔ (faceOfSign (homogenizedKochArrangement ε s) σ).Nonempty := by
  refine ⟨fun ⟨_, v, hv, _⟩ ↦ ⟨v.1, hv⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hv0 : v ≠ 0 := fun h0 ↦ zero_notMem_faceOfSign_of_ne_zero ε s hσ (h0 ▸ hv)
  exact ⟨Projectivization.mk' ℝ ⟨v, hv0⟩, ⟨v, hv0⟩, hv, rfl⟩
/-- Equality criterion for nonempty projective cells: `projCell ε s σ₁ = projCell ε s σ₂` iff
`σ₁ = σ₂` or `σ₁ = -σ₂`. -/
theorem projCell_eq_projCell_iff {ε : ℕ → ℝ} {s : ℕ} {σ₁ σ₂ : KochIndex s → SignType}
    (hσ₁ : σ₁ ≠ 0) (hne : (faceOfSign (homogenizedKochArrangement ε s) σ₁).Nonempty) :
    projCell ε s σ₁ = projCell ε s σ₂ ↔ σ₁ = σ₂ ∨ σ₁ = -σ₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ by rw [h2, projCell_neg])⟩
  obtain ⟨v, hv⟩ := hne
  have hv0 : v ≠ 0 := fun h0 ↦ zero_notMem_faceOfSign_of_ne_zero ε s hσ₁ (h0 ▸ hv)
  have hpre : ⟨v, hv0⟩ ∈ Projectivization.mk' ℝ ⁻¹' projCell ε s σ₂ := heq ▸ ⟨⟨v, hv0⟩, hv, rfl⟩
  rw [preimage_mk'_projCell] at hpre
  exact hpre.elim (fun h2 ↦ Or.inl (hv.symm.trans h2)) (fun h2 ↦ Or.inr (hv.symm.trans h2))
theorem disjoint_projCell_of_ne {ε : ℕ → ℝ} {s : ℕ} {σ₁ σ₂ : KochIndex s → SignType}
    (hne₁ : σ₁ ≠ σ₂) (hne₂ : σ₁ ≠ -σ₂) : Disjoint (projCell ε s σ₁) (projCell ε s σ₂) := by
  rw [Set.disjoint_left]; rintro p ⟨v, hv, rfl⟩ hp₂
  have hpre : v ∈ Projectivization.mk' ℝ ⁻¹' projCell ε s σ₂ := hp₂
  rw [preimage_mk'_projCell] at hpre
  exact hpre.elim (fun h2 ↦ hne₁ (hv.symm.trans h2)) (fun h2 ↦ hne₂ (hv.symm.trans h2))
private lemma sign_add_eq_of_abs_lt {a b : ℝ} {c : SignType} (hc : c ≠ 0)
    (ha : SignType.sign a = c) (hb : |b| < |a|) : SignType.sign (a + b) = c := by
  rcases signType_eq_one_or_neg_one hc with rfl | rfl
  · rw [sign_eq_one_iff] at ha ⊢; rw [abs_of_pos ha] at hb; linarith [(abs_lt.mp hb).1]
  · rw [sign_eq_neg_one_iff] at ha ⊢; rw [abs_of_neg ha] at hb; linarith [(abs_lt.mp hb).2]
private lemma exists_pos_mul_lt_abs {s : ℕ} (f g : KochIndex s → ℝ) (hg : ∀ i, g i ≠ 0) :
    ∃ δ > 0, ∀ i : KochIndex s, |f i| * δ < |g i| := by
  let rad : KochIndex s → ℝ := fun i ↦ |g i| / (|f i| + 1)
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  have hmin : 0 < S.min' (Finset.insert_nonempty 1 _) := by
    rw [Finset.lt_min'_iff]; rintro r hr; rcases Finset.mem_insert.mp hr with rfl | h
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact div_pos (abs_pos.mpr (hg i)) (by positivity)
  refine ⟨S.min' (Finset.insert_nonempty 1 _) / 2, half_pos hmin, fun i ↦ ?_⟩
  have hlt : S.min' (Finset.insert_nonempty 1 _) / 2 < rad i := lt_of_lt_of_le (half_lt_self hmin)
    (Finset.min'_le S (rad i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad
      (Finset.mem_univ i))))
  have h1 := (lt_div_iff₀ (by positivity : 0 < |f i| + 1)).mp hlt; nlinarith [abs_nonneg (f i)]
private lemma dehomogenize_mem_faceOfSign (ε : ℕ → ℝ) (s : ℕ) {τ : KochIndex s → SignType}
    {v : Fin 3 → ℝ} (hv : v ∈ faceOfSign (homogenizedKochArrangement ε s) τ) (hv2 : v 2 ≠ 0) :
    (faceOfSign (dualKochArrangement ε s) τ).Nonempty ∨
      (faceOfSign (dualKochArrangement ε s) (-τ)).Nonempty := by
  let q := mkPoint2 (v 0 / v 2) (v 1 / v 2)
  have heval (i : KochIndex s) : eval (dualKochArrangement ε s i) q =
      (v 2)⁻¹ * eval (homogenizedKochArrangement ε s i) v := by
    rw [eval_dualKochArrangement, eval_homogenizedKochArrangement]
    simp only [q, mkPoint2_zero, mkPoint2_one]; field_simp [hv2]
  rcases lt_or_gt_of_ne hv2 with hneg | hpos
  · exact Or.inr ⟨q, funext fun i ↦ by
      rw [signVector_apply, heval, sign_mul_of_neg (inv_lt_zero.mpr hneg), ← signVector_apply,
        congrFun hv i]; rfl⟩
  · exact Or.inl ⟨q, funext fun i ↦ by
      rw [signVector_apply, heval, sign_mul_of_pos (inv_pos.mpr hpos), ← signVector_apply,
        congrFun hv i]⟩
private lemma homogenize_mem_faceOfSign (ε : ℕ → ℝ) (s : ℕ) {τ : KochIndex s → SignType}
    (h : (faceOfSign (dualKochArrangement ε s) τ).Nonempty ∨
      (faceOfSign (dualKochArrangement ε s) (-τ)).Nonempty) :
    (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty := by
  have hone {ρ : KochIndex s → SignType} (hρ : (faceOfSign (dualKochArrangement ε s) ρ).Nonempty) :
      (faceOfSign (homogenizedKochArrangement ε s) ρ).Nonempty := by
    obtain ⟨q, hq⟩ := hρ; refine ⟨mkVec3 (q 0) (q 1) 1, funext fun i ↦ ?_⟩
    have hqi := congrFun hq i; rw [signVector_apply, eval_dualKochArrangement] at hqi
    simpa [signVector_apply, eval_homogenizedKochArrangement] using hqi
  exact h.elim hone fun hneg ↦ (nonempty_faceOfSign_homogenized_neg ε s τ).mp (hone hneg)
/-- A strict sign vector defines a nonempty homogenized cone iff either $\sigma$ or $-\sigma$
defines a nonempty affine 2D region of $K^*_s$. -/
theorem nonempty_faceOfSign_homogenized_iff_strict (ε : ℕ → ℝ) (s : ℕ)
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) :
    (faceOfSign (homogenizedKochArrangement ε s) σ).Nonempty ↔
      (faceOfSign (dualKochArrangement ε s) σ).Nonempty ∨
      (faceOfSign (dualKochArrangement ε s) (-σ)).Nonempty := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, homogenize_mem_faceOfSign ε s⟩; by_cases hv2 : v 2 ≠ 0
  · exact dehomogenize_mem_faceOfSign ε s hv hv2
  · push Not at hv2
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_mul_lt_abs (fun i ↦ kochPoint ε s i 1)
      (fun i ↦ eval (homogenizedKochArrangement ε s i) v) (fun i h0 ↦ hσ i (by
        have hvi := congrFun hv i; rw [signVector_apply, h0, sign_zero] at hvi; exact hvi.symm))
    have hw : mkVec3 (v 0) (v 1) δ ∈ faceOfSign (homogenizedKochArrangement ε s) σ := by
      rw [mem_faceOfSign_iff]; funext i; have hvi := congrFun hv i
      rw [signVector_apply, eval_homogenizedKochArrangement, hv2, mul_zero, add_zero] at hvi
      rw [signVector_apply, eval_homogenizedKochArrangement]
      refine sign_add_eq_of_abs_lt (hσ i) hvi ?_
      simp only [mkVec3_two, abs_mul, abs_of_pos hδ_pos]; simpa [hv2] using hδ_lt i
    exact dehomogenize_mem_faceOfSign ε s hw (by simp [hδ_pos.ne'])
/-- A wall sign vector on line $i$ defines a nonempty homogenized cone iff either $\tau$ or $-\tau$
defines a nonempty affine wall of $K^*_s$. -/
theorem nonempty_faceOfSign_homogenized_iff_wall (ε : ℕ → ℝ) (s : ℕ) {i : KochIndex s}
    {τ : KochIndex s → SignType} (hτ : IsWallSignVector i τ) :
    (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty ↔
      (faceOfSign (dualKochArrangement ε s) τ).Nonempty ∨
      (faceOfSign (dualKochArrangement ε s) (-τ)).Nonempty := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, homogenize_mem_faceOfSign ε s⟩; by_cases hv2 : v 2 ≠ 0
  · exact dehomogenize_mem_faceOfSign ε s hv hv2
  · push Not at hv2
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_mul_lt_abs
      (fun m ↦ kochPoint ε s m 1 - kochPoint ε s i 1)
      (fun m ↦ if m = i then 1 else eval (homogenizedKochArrangement ε s m) v) (fun m ↦ by
        split_ifs with hmi
        exacts [one_ne_zero, fun h0 ↦ hτ.2 m hmi (by
          have hvm := congrFun hv m; rw [signVector_apply, h0, sign_zero] at hvm; exact hvm.symm)])
    let w : Fin 3 → ℝ := mkVec3 (v 0) (v 1 - kochPoint ε s i 1 * δ) δ
    have hw : w ∈ faceOfSign (homogenizedKochArrangement ε s) τ := by
      rw [mem_faceOfSign_iff]; funext m; have hvm := congrFun hv m; rw [signVector_apply] at hvm ⊢
      by_cases hmi : m = i
      · subst hmi; rw [hτ.1] at hvm ⊢; have hv0 := sign_eq_zero_iff.mp hvm
        rw [eval_homogenizedKochArrangement, hv2, mul_zero, add_zero] at hv0
        rw [eval_homogenizedKochArrangement]; simp only [w, mkVec3_zero, mkVec3_one, mkVec3_two]
        rw [show v 1 - kochPoint ε s m 1 * δ - kochPoint ε s m 0 * v 0 + kochPoint ε s m 1 * δ =
          v 1 - kochPoint ε s m 0 * v 0 by ring, hv0, sign_zero]
      · rw [show eval (homogenizedKochArrangement ε s m) w =
            eval (homogenizedKochArrangement ε s m) v +
              (kochPoint ε s m 1 - kochPoint ε s i 1) * δ by
          rw [eval_homogenizedKochArrangement, eval_homogenizedKochArrangement, hv2]
          simp only [w, mkVec3_zero, mkVec3_one, mkVec3_two]; ring]
        refine sign_add_eq_of_abs_lt (hτ.2 m hmi) hvm ?_
        have hlt := hδ_lt m; simp only [hmi, ↓reduceIte] at hlt; rwa [abs_mul, abs_of_pos hδ_pos]
    exact dehomogenize_mem_faceOfSign ε s hw (by simp [w, hδ_pos.ne'])
/-- Every nonempty projective cell `projCell ε s τ` with `0 ∉ faceOfSign H τ` is connected. -/
theorem isConnected_projCell (ε : ℕ → ℝ) (s : ℕ) {τ : KochIndex s → SignType}
    (h0 : (0 : Fin 3 → ℝ) ∉ faceOfSign (homogenizedKochArrangement ε s) τ)
    (hne : (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty) :
    IsConnected (projCell ε s τ) := by
  let F := faceOfSign (homogenizedKochArrangement ε s) τ
  have hF_conn : IsConnected F := (convex_faceOfSign _ τ).isConnected hne
  let g : F → ℙ ℝ (Fin 3 → ℝ) := fun x ↦ Projectivization.mk' ℝ ⟨x.1, fun hx0 ↦ h0 (hx0 ▸ x.2)⟩
  have hg_cont : Continuous g :=
    Projectivization.continuous_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hrange : Set.range g = projCell ε s τ := by
    ext p; simp only [Set.mem_range, projCell_def, Set.mem_image, g]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1, fun hx0 ↦ h0 (hx0 ▸ x.2)⟩, x.2, hx⟩,
      fun ⟨v, hv, hp⟩ ↦ ⟨⟨v.1, hv⟩, hp⟩⟩
  have : Nonempty F := hne.to_subtype; have : ConnectedSpace F := Subtype.connectedSpace hF_conn
  rw [← hrange]; exact isConnected_range hg_cont
private lemma isOpen_cone_of_sign_cond {s : ℕ} (P : KochIndex s → Prop)
    (f : KochIndex s → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (τ : KochIndex s → SignType)
    (hτ : ∀ m, P m → τ m ≠ 0) : IsOpen
      {v : {v : Fin 3 → ℝ // v ≠ 0} | ∀ m, P m → SignType.sign (f m v.1) = τ m} := by
  classical
  have hset : {v : {v : Fin 3 → ℝ // v ≠ 0} | ∀ m, P m → SignType.sign (f m v.1) = τ m} =
      ⋂ m ∈ Finset.univ.filter P, {v : {v : Fin 3 → ℝ // v ≠ 0} | 0 < (τ m : ℝ) * f m v.1} := by
    ext v; simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv m hm ↦ (coe_signType_mul_pos_iff (hτ m hm) _).mpr (hv m hm),
      fun hv m hm ↦ (coe_signType_mul_pos_iff (hτ m hm) _).mp (hv m hm)⟩
  rw [hset]; refine isOpen_biInter_finset fun m _ ↦ isOpen_lt continuous_const
    (continuous_const.mul ((f m).continuous_of_finiteDimensional.comp continuous_subtype_val))
/-- For any strict sign vector $\sigma$, `projCell ε s σ` is open in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isOpen_projCell_of_isStrictSignVector (ε : ℕ → ℝ) (s : ℕ)
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) : IsOpen (projCell ε s σ) := by
  refine Projectivization.isOpenMap_mk' _ ?_
  rw [show {v : {v : Fin 3 → ℝ // v ≠ 0} | v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ} =
    {v | ∀ m, True → SignType.sign (homogenizedKochForm ε s m v.1) = σ m} by ext; simp [funext_iff]]
  exact isOpen_cone_of_sign_cond (fun _ ↦ True) (homogenizedKochForm ε s) σ (fun m _ ↦ hσ m)
private lemma connectedComponentIn_eq_of_clopen_cover {ε : ℕ → ℝ} {s : ℕ}
    {S : Set (ℙ ℝ (Fin 3 → ℝ))} {P : (KochIndex s → SignType) → Prop}
    {W : (KochIndex s → SignType) → Set (ℙ ℝ (Fin 3 → ℝ))}
    (hW_open : ∀ τ, P τ → IsOpen (W τ)) (hSW : ∀ τ, P τ → S ∩ W τ = projCell ε s τ)
    (hcover : ∀ y ∈ S, ∃ τ, P τ ∧ y ∈ projCell ε s τ) {τ₀ : KochIndex s → SignType}
    (hP₀ : P τ₀) (hτ₀_ne : τ₀ ≠ 0)
    (hne : (faceOfSign (homogenizedKochArrangement ε s) τ₀).Nonempty) {x : ℙ ℝ (Fin 3 → ℝ)}
    (hx : x ∈ projCell ε s τ₀) : connectedComponentIn S x = projCell ε s τ₀ := by
  have hsub : projCell ε s τ₀ ⊆ S := fun y hy ↦ ((hSW τ₀ hP₀).symm.subset hy).1
  have hconn := isConnected_projCell ε s (zero_notMem_faceOfSign_of_ne_zero ε s hτ₀_ne) hne
  refine Subset.antisymm ?_ (hconn.isPreconnected.subset_connectedComponentIn hx hsub)
  let V := ⋃ (τ : KochIndex s → SignType) (_ : P τ ∧ τ ≠ τ₀ ∧ τ ≠ -τ₀), W τ
  have hV_open : IsOpen V := isOpen_iUnion fun τ ↦ isOpen_iUnion fun h ↦ hW_open τ h.1
  let xS : S := ⟨x, hsub hx⟩; let T : Set S := {y : S | (y : ℙ ℝ (Fin 3 → ℝ)) ∈ projCell ε s τ₀}
  have hT_eq : T = Subtype.val ⁻¹' W τ₀ := by
    ext y; change (y : ℙ ℝ (Fin 3 → ℝ)) ∈ projCell ε s τ₀ ↔ (y : ℙ ℝ (Fin 3 → ℝ)) ∈ W τ₀
    rw [← hSW τ₀ hP₀]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2, h⟩⟩
  have hTc_eq : Tᶜ = Subtype.val ⁻¹' V := by
    ext y; change (y : ℙ ℝ (Fin 3 → ℝ)) ∉ projCell ε s τ₀ ↔ (y : ℙ ℝ (Fin 3 → ℝ)) ∈ V
    simp only [V, Set.mem_iUnion]
    refine ⟨fun hnot ↦ ?_, fun ⟨τ, ⟨hP, hne1, hne2⟩, hyW⟩ hy₀ ↦ ?_⟩
    · obtain ⟨τ, hP, hyτ⟩ := hcover y.1 y.2
      exact ⟨τ, ⟨hP, fun h1 ↦ hnot (h1 ▸ hyτ), fun h2 ↦ hnot (by rwa [h2, projCell_neg] at hyτ)⟩,
        ((hSW τ hP).symm.subset hyτ).2⟩
    · exact Set.disjoint_left.mp (disjoint_projCell_of_ne hne1 hne2)
        ((hSW τ hP).subset ⟨y.2, hyW⟩) hy₀
  have hT_clopen : IsClopen T :=
    ⟨isOpen_compl_iff.mp (hTc_eq ▸ hV_open.preimage continuous_subtype_val),
      hT_eq ▸ (hW_open τ₀ hP₀).preimage continuous_subtype_val⟩
  have hsubT : connectedComponent xS ⊆ T :=
    isPreconnected_connectedComponent.subset_isClopen hT_clopen ⟨xS, mem_connectedComponent, hx⟩
  rw [connectedComponentIn_eq_image (hsub hx)]; rintro z ⟨y, hy, rfl⟩; exact hsubT hy
private lemma projCell_subset_projComplement (ε : ℕ → ℝ) (s : ℕ) {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) : projCell ε s σ ⊆ projComplement (projDualKochArrangement ε s) :=
  by rintro _ ⟨v, hv, rfl⟩ _ hL hpL
     obtain ⟨i, rfl⟩ := mem_projDualKochArrangement_iff.mp hL
     rw [Projectivization.mk'_eq_mk, mk_mem_projDualLine_iff] at hpL; have hvi := congrFun hv i
     rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply, hpL,
       sign_zero] at hvi; exact hσ i hvi.symm
private lemma mem_projComplement_exists_strictSignVector (ε : ℕ → ℝ) (s : ℕ)
    {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p ∈ projComplement (projDualKochArrangement ε s)) :
    ∃ σ : KochIndex s → SignType, IsStrictSignVector σ ∧ p ∈ projCell ε s σ := by
  refine ⟨signVector (homogenizedKochArrangement ε s) p.rep, fun i h0 ↦ ?_,
    ⟨p.rep, p.rep_ne_zero⟩, rfl, p.mk_rep⟩
  rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply,
    sign_eq_zero_iff] at h0
  exact hp (projDualLine ε s i) (mem_projDualKochArrangement_iff.mpr ⟨i, rfl⟩)
    (p.mk_rep ▸ (mk_mem_projDualLine_iff ε s i p.rep_ne_zero).mpr h0)
/-- Characterization of topological projective 2D faces of `projDualKochArrangement ε s` as
projective cells `projCell ε s σ` of strict sign vectors with nonempty `edgeFinset` on $\sigma$
or $-\sigma$. -/
theorem isProjFace_iff_exists_strictSignVector {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (R : Set (ℙ ℝ (Fin 3 → ℝ))) :
    IsProjFace (projDualKochArrangement ε s) R ↔
      ∃ σ : KochIndex s → SignType, IsStrictSignVector σ ∧
        ((edgeFinset σ).Nonempty ∨ (edgeFinset (-σ)).Nonempty) ∧ R = projCell ε s σ := by
  have hcomp_eq {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
      (hne : (faceOfSign (homogenizedKochArrangement ε s) σ).Nonempty) {x : ℙ ℝ (Fin 3 → ℝ)}
      (hx : x ∈ projCell ε s σ) :
      connectedComponentIn (projComplement (projDualKochArrangement ε s)) x = projCell ε s σ :=
    connectedComponentIn_eq_of_clopen_cover (fun _ ↦ isOpen_projCell_of_isStrictSignVector ε s)
      (fun _ hτ ↦ inter_eq_self_of_subset_right (projCell_subset_projComplement ε s hτ))
      (fun _ ↦ mem_projComplement_exists_strictSignVector ε s) hσ (strictSignVector_ne_zero hσ)
      hne hx
  constructor
  · rintro ⟨_, x, hxS, rfl⟩
    obtain ⟨σ, hσ, hxσ⟩ := mem_projComplement_exists_strictSignVector ε s hxS
    have hne := (nonempty_projCell_iff ε s (strictSignVector_ne_zero hσ)).mp ⟨x, hxσ⟩
    exact ⟨σ, hσ, by rwa [← nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ,
      ← nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ.neg,
      ← nonempty_faceOfSign_homogenized_iff_strict ε s hσ], hcomp_eq hσ hne hxσ⟩
  · rintro ⟨σ, hσ, hedge, rfl⟩
    have hne : (faceOfSign (homogenizedKochArrangement ε s) σ).Nonempty := by
      rwa [nonempty_faceOfSign_homogenized_iff_strict ε s hσ,
        nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ,
        nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat hσ.neg]
    obtain ⟨x, hx⟩ := (nonempty_projCell_iff ε s (strictSignVector_ne_zero hσ)).mpr hne
    exact ⟨⟨x, hx⟩, x, projCell_subset_projComplement ε s hσ hx, (hcomp_eq hσ hne hx).symm⟩
private noncomputable def wallOpenCone (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s)
    (τ : KochIndex s → SignType) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  Projectivization.mk' ℝ '' {v : {v : Fin 3 → ℝ // v ≠ 0} |
    ∀ m : KochIndex s, m ≠ i → SignType.sign (homogenizedKochForm ε s m v.1) = τ m}
private lemma isOpen_wallOpenCone (ε : ℕ → ℝ) (s : ℕ) {i : KochIndex s}
    {τ : KochIndex s → SignType} (hτ : IsWallSignVector i τ) : IsOpen (wallOpenCone ε s i τ) :=
  Projectivization.isOpenMap_mk' _ (isOpen_cone_of_sign_cond (· ≠ i) _ τ hτ.2)
private lemma projCell_subset_projLineOpenLocus (ε : ℕ → ℝ) (s : ℕ) {i : KochIndex s}
    {τ : KochIndex s → SignType} (hτ : IsWallSignVector i τ) :
    projCell ε s τ ⊆ projLineOpenLocus (projDualKochArrangement ε s) (projDualLine ε s i) := by
  rintro p ⟨v, hv, rfl⟩
  rw [mem_projLineOpenLocus_iff, Projectivization.mk'_eq_mk, mk_mem_projDualLine_iff]
  refine ⟨?_, fun L' hL' hne hpL' ↦ ?_⟩
  · have hvi := congrFun hv i
    rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply,
      hτ.1] at hvi; exact sign_eq_zero_iff.mp hvi
  · obtain ⟨m, rfl⟩ := mem_projDualKochArrangement_iff.mp hL'
    rw [mk_mem_projDualLine_iff] at hpL'; have hvm := congrFun hv m
    rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply, hpL',
      sign_zero] at hvm; exact hτ.2 m (fun h ↦ hne (congrArg (projDualLine ε s) h)) hvm.symm
private lemma inter_wallOpenCone_eq_projCell (ε : ℕ → ℝ) (s : ℕ) {i : KochIndex s}
    {τ : KochIndex s → SignType} (hτ : IsWallSignVector i τ) :
    projLineOpenLocus (projDualKochArrangement ε s) (projDualLine ε s i) ∩
      wallOpenCone ε s i τ = projCell ε s τ := by
  refine Subset.antisymm ?_ fun p hp ↦ ⟨projCell_subset_projLineOpenLocus ε s hτ hp, ?_⟩
  · rintro p ⟨hpL, w, hw, rfl⟩; refine ⟨w, funext fun m ↦ ?_, rfl⟩
    rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply]
    by_cases hmi : m = i
    · subst hmi; have h1 := hpL.1; rw [Projectivization.mk'_eq_mk, mk_mem_projDualLine_iff] at h1
      rw [h1, sign_zero, hτ.1]
    · exact hw m hmi
  · rcases hp with ⟨v, hv, rfl⟩; refine ⟨v, fun m _ ↦ ?_, rfl⟩
    have hvm := congrFun hv m
    rwa [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply] at hvm
private lemma mem_projLineOpenLocus_exists_wallSignVector {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (i : KochIndex s) {p : ℙ ℝ (Fin 3 → ℝ)}
    (hp : p ∈ projLineOpenLocus (projDualKochArrangement ε s) (projDualLine ε s i)) :
    ∃ τ : KochIndex s → SignType, IsWallSignVector i τ ∧ p ∈ projCell ε s τ := by
  refine ⟨signVector (homogenizedKochArrangement ε s) p.rep, ⟨?_, fun m hmi h0 ↦ ?_⟩,
    ⟨p.rep, p.rep_ne_zero⟩, rfl, p.mk_rep⟩
  · rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply,
      sign_eq_zero_iff]
    exact (mk_mem_projDualLine_iff ε s i p.rep_ne_zero).mp (p.mk_rep.symm ▸ hp.1)
  · rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply,
      sign_eq_zero_iff] at h0
    exact hp.2 (projDualLine ε s m) (mem_projDualKochArrangement_iff.mpr ⟨m, rfl⟩)
      (fun heq ↦ hmi (projDualLine_injective hs hflat heq))
      (p.mk_rep ▸ (mk_mem_projDualLine_iff ε s m p.rep_ne_zero).mpr h0)
/-- Characterization of topological projective 1D edges of `projDualKochArrangement ε s` as
nonempty projective cells `projCell ε s τ` of wall sign vectors $\tau$. -/
theorem isProjEdge_iff_exists_wallSignVector {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (E : Set (ℙ ℝ (Fin 3 → ℝ))) :
    IsProjEdge (projDualKochArrangement ε s) E ↔
      ∃ (i : KochIndex s) (τ : KochIndex s → SignType), IsWallSignVector i τ ∧
        (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty ∧ E = projCell ε s τ := by
  have hcomp_eq (i : KochIndex s) {τ : KochIndex s → SignType} (hτ : IsWallSignVector i τ)
      (hne : (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty) {x : ℙ ℝ (Fin 3 → ℝ)}
      (hx : x ∈ projCell ε s τ) : connectedComponentIn
        (projLineOpenLocus (projDualKochArrangement ε s) (projDualLine ε s i)) x =
      projCell ε s τ := connectedComponentIn_eq_of_clopen_cover
      (fun _ ↦ isOpen_wallOpenCone ε s) (fun _ ↦ inter_wallOpenCone_eq_projCell ε s)
      (fun _ ↦ mem_projLineOpenLocus_exists_wallSignVector hs hflat i)
      hτ (wallSignVector_ne_zero hτ) hne hx
  constructor
  · rintro ⟨_, L, hL, x, hxL, rfl⟩; obtain ⟨i, rfl⟩ := mem_projDualKochArrangement_iff.mp hL
    obtain ⟨τ, hτ, hxτ⟩ := mem_projLineOpenLocus_exists_wallSignVector hs hflat i hxL
    have hne := (nonempty_projCell_iff ε s (wallSignVector_ne_zero hτ)).mp ⟨x, hxτ⟩
    exact ⟨i, τ, hτ, hne, hcomp_eq i hτ hne hxτ⟩
  · rintro ⟨i, τ, hτ, hne, rfl⟩
    obtain ⟨x, hx⟩ := (nonempty_projCell_iff ε s (wallSignVector_ne_zero hτ)).mpr hne
    exact ⟨⟨x, hx⟩, projDualLine ε s i, mem_projDualKochArrangement_iff.mpr ⟨i, rfl⟩,
      x, projCell_subset_projLineOpenLocus ε s hτ hx, (hcomp_eq i hτ hne hx).symm⟩
private lemma eq_wallSign_of_mem_closure_cone {ε : ℕ → ℝ} {s : ℕ} {i : KochIndex s}
    {σ' τ : KochIndex s → SignType} (hσ' : IsStrictSignVector σ') (hτ : IsWallSignVector i τ)
    {v : {v : Fin 3 → ℝ // v ≠ 0}} (hvτ : v.1 ∈ faceOfSign (homogenizedKochArrangement ε s) τ)
    (hvc : v ∈ closure
      {w : {w : Fin 3 → ℝ // w ≠ 0} | w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ'}) :
    τ = wallSign σ' i := by
  funext m; by_cases hmi : m = i
  · subst hmi; exact hτ.1.trans (wallSign_self σ' m).symm
  · rw [wallSign_of_ne σ' hmi]
    let g : {w : Fin 3 → ℝ // w ≠ 0} → ℝ := fun w ↦ (σ' m : ℝ) * homogenizedKochForm ε s m w.1
    have hg_cont : Continuous g := continuous_const.mul
      ((homogenizedKochForm ε s m).continuous_of_finiteDimensional.comp continuous_subtype_val)
    have hsub : {w : {w : Fin 3 → ℝ // w ≠ 0} |
          w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ'} ⊆ g ⁻¹' Ici 0 := fun w hw ↦ by
      have hwm := congrFun hw m
      rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply] at hwm
      exact le_of_lt ((coe_signType_mul_pos_iff (hσ' m) _).mpr hwm)
    have hnonneg := closure_minimal hsub (isClosed_Ici.preimage hg_cont) hvc
    have hvm := congrFun hvτ m
    rw [signVector_apply, eval_homogenizedKochArrangement, ← homogenizedKochForm_apply] at hvm
    have hτ_pos := (coe_signType_mul_pos_iff (hτ.2 m hmi) _).mpr hvm
    by_contra hne; have hneg_eq : (σ' m : ℝ) = -(τ m : ℝ) := by
      rcases signType_eq_one_or_neg_one (hτ.2 m hmi) with ht | ht <;>
        rcases hσ'.eq_one_or_neg_one m with hs | hs <;> simp_all
    change 0 ≤ (σ' m : ℝ) * homogenizedKochForm ε s m v.1 at hnonneg
    rw [hneg_eq, neg_mul] at hnonneg; linarith
private lemma projCell_wallSign_subset_closure (ε : ℕ → ℝ) (s : ℕ)
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) (i : KochIndex s) :
    projCell ε s (wallSign σ i) ⊆ closure (projCell ε s σ) := by
  rintro p ⟨v, hv, rfl⟩; rw [mem_closure_iff]; intro o ho hp_mem
  obtain ⟨O₂, hO₂_open, hO₂_eq⟩ := isOpen_induced_iff.mp
    (ho.preimage Projectivization.continuous_mk')
  have hvO₂ : v.1 ∈ O₂ := by
    have hv_pre : v ∈ Projectivization.mk' ℝ ⁻¹' o := hp_mem; rwa [← hO₂_eq] at hv_pre
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ v.1 + t • mkVec3 0 (σ i : ℝ) 0
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.isOpen_iff.mp (hO₂_open.preimage hγ_cont) 0
    (by simpa [γ] using hvO₂)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := exists_pos_mul_lt_abs (fun _ ↦ (1 : ℝ))
    (fun m ↦ if m = i then 1 else eval (homogenizedKochArrangement ε s m) v.1) (fun m ↦ by
      split_ifs with hmi
      exacts [one_ne_zero, fun h0 ↦ hσ m (by
        have hvm := congrFun hv m
        rw [wallSign_of_ne σ hmi, signVector_apply, h0, sign_zero] at hvm; exact hvm.symm)])
  let t := min (ε₀ / 2) δ₀; have ht_pos : 0 < t := lt_min (half_pos hε₀_pos) hδ₀_pos
  have ht_mem_O₂ : γ t ∈ O₂ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos))
  have hγ_face : γ t ∈ faceOfSign (homogenizedKochArrangement ε s) σ := by
    rw [mem_faceOfSign_iff]; funext m
    rw [signVector_apply, show eval (homogenizedKochArrangement ε s m) (γ t) =
        eval (homogenizedKochArrangement ε s m) v.1 + (σ i : ℝ) * t by
      rw [eval_homogenizedKochArrangement, eval_homogenizedKochArrangement]
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring]
    by_cases hmi : m = i
    · subst hmi; have hvi := congrFun hv m
      rw [wallSign_self, signVector_apply, sign_eq_zero_iff] at hvi; rw [hvi, zero_add]
      rcases hσ.eq_one_or_neg_one m with h1 | h2
      exacts [by simp [h1, sign_pos ht_pos], by simp [h2, sign_neg (neg_lt_zero.mpr ht_pos)]]
    · have hvm := congrFun hv m; rw [wallSign_of_ne σ hmi, signVector_apply] at hvm
      refine sign_add_eq_of_abs_lt (hσ m) hvm ?_
      have hlt := hδ₀_lt m; simp only [hmi, ↓reduceIte, abs_one, one_mul] at hlt
      have h_abs_σ : |(σ i : ℝ)| = 1 := by
        rcases hσ.eq_one_or_neg_one i with h1 | h1 <;> simp [h1]
      rw [abs_mul, h_abs_σ, one_mul, abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_right _ _) hlt
  have hγ_ne : γ t ≠ 0 :=
    fun h0 ↦ zero_notMem_faceOfSign_of_ne_zero ε s (strictSignVector_ne_zero hσ) (h0 ▸ hγ_face)
  exact ⟨Projectivization.mk' ℝ ⟨γ t, hγ_ne⟩, by
    change ⟨γ t, hγ_ne⟩ ∈ Projectivization.mk' ℝ ⁻¹' o; rwa [← hO₂_eq], ⟨γ t, hγ_ne⟩, hγ_face, rfl⟩
/-- **Projective Closure-Incidence Criterion**: for strict $\sigma$ and wall sign vector $\tau$ on
line $i$ with nonempty homogenized cone, `projCell ε s τ ⊆ closure (projCell ε s σ)` iff
$\tau = \mathrm{wallSign}(\sigma, i)$ or $\tau = \mathrm{wallSign}(-\sigma, i)$. -/
theorem projCell_subset_closure_projCell_iff (ε : ℕ → ℝ) (s : ℕ)
    {σ τ : KochIndex s → SignType} {i : KochIndex s}
    (hσ : IsStrictSignVector σ) (hτ : IsWallSignVector i τ)
    (hneτ : (faceOfSign (homogenizedKochArrangement ε s) τ).Nonempty) :
    projCell ε s τ ⊆ closure (projCell ε s σ) ↔
      τ = wallSign σ i ∨ τ = wallSign (-σ) i := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hneτ
    have hv0 : v ≠ 0 :=
      fun h0 ↦ zero_notMem_faceOfSign_of_ne_zero ε s (wallSignVector_ne_zero hτ) (h0 ▸ hv)
    have hpre : ⟨v, hv0⟩ ∈ Projectivization.mk' ℝ ⁻¹' closure (projCell ε s σ) :=
      hsub ⟨⟨v, hv0⟩, hv, rfl⟩
    rw [IsOpenMap.preimage_closure_eq_closure_preimage Projectivization.isOpenMap_mk'
      Projectivization.continuous_mk', preimage_mk'_projCell] at hpre
    have hunion : {w : {w : Fin 3 → ℝ // w ≠ 0} |
          w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ ∨
          w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) (-σ)} =
        {w | w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) σ} ∪
        {w | w.1 ∈ faceOfSign (homogenizedKochArrangement ε s) (-σ)} := rfl
    rw [hunion, closure_union] at hpre
    exact hpre.elim (fun hc1 ↦ Or.inl (eq_wallSign_of_mem_closure_cone hσ hτ hv hc1))
      (fun hc2 ↦ Or.inr (eq_wallSign_of_mem_closure_cone hσ.neg hτ hv hc2))
  · exact h.elim (fun h1 ↦ h1 ▸ projCell_wallSign_subset_closure ε s hσ i)
      (fun h2 ↦ by rw [h2, wallSign_neg_eq, projCell_neg]; exact
        projCell_wallSign_subset_closure ε s hσ i)
/-- **Exact Projective Edge-Count Bridge**: for $s \ge 1$, a sufficiently flat schedule
$\varepsilon$, strict $\sigma$, and $R \in \mathrm{ProjFace}(\mathcal{A}_s)$ with
$R = \mathrm{projCell}(\varepsilon, s, \sigma)$, `projFaceEdgeCount` equals
`|edgeFinset σ ∪ edgeFinset (-σ)|`. -/
theorem projFaceEdgeCount_projCell_eq {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ)
    (R : ProjFace (projDualKochArrangement ε s)) (hR : R.1 = projCell ε s σ) :
    projFaceEdgeCount (projDualKochArrangement ε s) R =
      (edgeFinset σ ∪ edgeFinset (-σ)).card := by
  let 𝒜 := projDualKochArrangement ε s; let U := edgeFinset σ ∪ edgeFinset (-σ)
  have hwall_nonempty_iff (i : KochIndex s) :
      (faceOfSign (homogenizedKochArrangement ε s) (wallSign σ i)).Nonempty ↔ i ∈ U := by
    rw [nonempty_faceOfSign_homogenized_iff_wall ε s (isWallSignVector_wallSign hσ i),
      ← wallSign_neg_eq, nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ i,
      nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ.neg i]; simp [U]
  let f : U → ProjEdge 𝒜 := fun idx ↦
    ⟨projCell ε s (wallSign σ idx.1), (isProjEdge_iff_exists_wallSignVector hs hflat _).mpr
      ⟨idx.1, wallSign σ idx.1, isWallSignVector_wallSign hσ idx.1,
        (hwall_nonempty_iff idx.1).mpr idx.2, rfl⟩⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hwall := (projCell_eq_projCell_iff
      (wallSignVector_ne_zero (isWallSignVector_wallSign hσ a.1))
      ((hwall_nonempty_iff a.1).mpr a.2)).mp (congrArg Subtype.val hab)
    apply Subtype.ext; by_contra hab_ne; rcases hwall with h1 | h2
    · have h0 := congrFun h1 a.1; rw [wallSign_self, wallSign_of_ne σ hab_ne] at h0
      exact hσ a.1 h0.symm
    · have h0 := congrFun h2 a.1; change wallSign σ a.1 a.1 = -(wallSign σ b.1 a.1) at h0
      rw [wallSign_self, wallSign_of_ne σ hab_ne] at h0; exact (hσ.neg a.1) h0.symm
  have hrange : Set.range f = {E : ProjEdge 𝒜 | E.1 ⊆ closure R.1} := by
    ext E; simp only [Set.mem_range]; refine ⟨fun ⟨idx, hidx⟩ ↦ ?_, fun hsub ↦ ?_⟩
    · change E.1 ⊆ closure R.1; rw [← hidx, hR]
      exact (projCell_subset_closure_projCell_iff ε s hσ (isWallSignVector_wallSign hσ idx.1)
        ((hwall_nonempty_iff idx.1).mpr idx.2)).mpr (Or.inl rfl)
    · obtain ⟨i, τ, hτ, hneτ, hE_eq⟩ := (isProjEdge_iff_exists_wallSignVector hs hflat E.1).mp E.2
      change E.1 ⊆ closure R.1 at hsub; rw [hE_eq, hR] at hsub
      have hτ_eq := (projCell_subset_closure_projCell_iff ε s hσ hτ hneτ).mp hsub
      have hcell_eq : projCell ε s τ = projCell ε s (wallSign σ i) :=
        hτ_eq.elim (fun h ↦ h ▸ rfl) (fun h ↦ by rw [h, wallSign_neg_eq, projCell_neg])
      have hne_wall : (faceOfSign (homogenizedKochArrangement ε s) (wallSign σ i)).Nonempty :=
        hτ_eq.elim (fun h ↦ h ▸ hneτ) (fun h ↦ by
          rwa [h, wallSign_neg_eq, nonempty_faceOfSign_homogenized_neg] at hneτ)
      exact ⟨⟨i, (hwall_nonempty_iff i).mp hne_wall⟩, ProjEdge.ext (hcell_eq.symm.trans hE_eq.symm)⟩
  rw [projFaceEdgeCount_def, ← hrange, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- For every $s \ge 1$ and sufficiently flat schedule $\varepsilon$, the type of projective 1D
edges `ProjEdge (projDualKochArrangement ε s)` is finite. -/
theorem finite_projEdge_projDualKochArrangement {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    Finite (ProjEdge (projDualKochArrangement ε s)) := by
  choose _ hτf using fun E : ProjEdge (projDualKochArrangement ε s) ↦
    (isProjEdge_iff_exists_wallSignVector hs hflat E.1).mp E.2
  have hinj : Function.Injective (fun E : ProjEdge (projDualKochArrangement ε s) ↦
      (hτf E).choose) := by
    intro E₁ E₂ hEq
    apply ProjEdge.ext
    exact ((hτf E₁).choose_spec.2.2.trans (congrArg (projCell ε s) hEq)).trans
      (hτf E₂).choose_spec.2.2.symm
  exact Finite.of_injective _ hinj

end Papers.arxiv_2302_14125
