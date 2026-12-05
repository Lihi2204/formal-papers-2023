module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louisa F. Barnsley, Michael F. Barnsley,
   "Blowups and Tops of Overlapping Iterated Function Systems", arXiv:2302.10372,
   https://arxiv.org/abs/2302.10372v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2302_10372.Preliminaries

/-!
# Strichartz Fractal Blowups, Stopping-Time Tilings, and Reverse IFS Minkowski Sums

This module formalizes under standard Lean axioms Section 4 of Louisa F. Barnsley and Michael F.
Barnsley, *Blowups and Tops of Overlapping Iterated Function Systems* (`arXiv:2302.10372v1`):
Euclidean similitudes and Haar volume scaling on `EuclideanSpace ℝ (Fin n)`, contracting similitude
iterated function systems (`SimilitudeIFS`) with concrete OSC witnesses, Strichartz blowup levels
$A_j = f_{-\mathbf{k}|j}(A)$ and fractal blowups $\mathcal{A}(\mathbf{k})$, equal-ratio and general
multi-ratio stopping-time collections $\Pi_S(\mathbf{k}|l)$, Strichartz's blowup theorem under the
open set condition, and Strichartz's Minkowski-sum decomposition $\mathcal{A}(\overline{i_0}) =
A + D$ via reverse iterated function systems.

## Main declarations

- `Papers.arxiv_2302_10372.similitudeMap`, `Papers.arxiv_2302_10372.volume_image_similitudeMap`,
  `Papers.arxiv_2302_10372.IsEuclideanSimilarityWith`,
  `Papers.arxiv_2302_10372.AreSimilarSetsWith`
- `Papers.arxiv_2302_10372.SimilitudeIFS`, `Papers.arxiv_2302_10372.SimilitudeIFS.attractor`,
  `Papers.arxiv_2302_10372.homothetySimilitudeIFS`,
  `Papers.arxiv_2302_10372.dyadicCubeSimilitudeIFS`,
  `Papers.arxiv_2302_10372.cantorReflectionSimilitudeIFS`
- `Papers.arxiv_2302_10372.SimilitudeIFS.blowupLevel`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.fractalBlowup`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.equalRatioCollection`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.ncard_equalRatioCollection_succ_diff`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.stoppingCollection`
- `Papers.arxiv_2302_10372.SimilitudeIFS.BlowupPieceIndex`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.exists_blowupPiece_inter_ball_bound`,
  `Papers.arxiv_2302_10372.SimilitudeIFS.strichartz_blowup_theorem`,
  `Papers.arxiv_2302_10372.not_exists_piece_count_le_mul_pow_all_pos`
- `Papers.arxiv_2302_10372.homothetyRIFSMap`,
  `Papers.arxiv_2302_10372.fractalBlowup_const_eq_attractor_add_forwardOrbit`,
  `Papers.arxiv_2302_10372.isReverseIFS_homothetyRIFSRestrict`,
  `Papers.arxiv_2302_10372.exists_uniform_discrete_forwardOrbit_homothetyRIFSMap`,
  `Papers.arxiv_2302_10372.discreteTopology_forwardOrbit_homothetyRIFSMap`,
  `Papers.arxiv_2302_10372.properSpace_forwardOrbit_homothetyRIFSMap`

## Source correspondence

- `strichartz-barnsleyF1.tex`: Section 4 (`\label{blowupsec}`,
  lines 366–491), Equations `(\ref{equationA})` and `(\ref{equation1})`, Theorem 3
  (`\label{strichtheorem}`, lines 394–467), and Theorem 4 (`\label{theorem4}`, lines 469–491).

## Formalization notes

1. In `arXiv:2302.10372v1`, Section 4, Theorem 3 (`\label{strichtheorem}`, lines 399–400), the
   bound "at most a multiple of $R^n$" holds for all $R \ge 1$ (and $C_0(R + 1)^n$ holds for all
   $R \ge 0$), whereas for $n \ge 1$ and $0 < R \to 0^+$ any constant $C$ satisfies $C R^n < 1$
   while a ball centered on a nonempty piece meets at least one piece
   (`not_exists_piece_count_le_mul_pow_all_pos`,
   `not_exists_dyadicCube_blowupPiece_le_mul_pow_all_pos`).
2. In `arXiv:2302.10372v1`, Section 4 (lines 379 and 464–465), $1 \le a_j \le a_{\max}$, and under
   $\eta^-(\mathbf{m}) < \eta(\mathbf{k}|l) \le \eta(\mathbf{m})$ (lines 451–453) the scaling
   ratios of $f_{-\mathbf{k}|l}(f_{\mathbf{m}}(A))$ lie in $(r^{a_{\max}}, 1] = (r_{\min}, 1]$
   rather than $[r^{a_{\max}}, r]$: at $l = 1$, $\mathbf{m} = [k_0]$ yields $A$ with ratio $1 > r$
   (`SimilitudeIFS.exists_stoppingCollection_scale_eq_one_gt_maxRatio`).
-/

@[expose] public section
namespace Papers.arxiv_2302_10372
open Set Filter TopologicalSpace Metric MeasureTheory Module
open scoped ENNReal NNReal Pointwise Topology
local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Euclidean Similitudes and Volume / Metric Scaling -/
section EuclideanSimilitudes
variable {n : ℕ}

/-- Orthogonal Euclidean similitude $x \mapsto r \cdot U(x) + b$ on `EuclideanSpace ℝ (Fin n)`. -/
def similitudeMap (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b x : Euc[n]) : Euc[n] := r • U x + b
lemma similitudeMap_def (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]) :
    similitudeMap r U b = fun x ↦ r • U x + b := rfl
@[simp, grind =] lemma similitudeMap_apply (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b x : Euc[n]) :
    similitudeMap r U b x = r • U x + b := rfl
@[simp] lemma similitudeMap_one_refl_zero :
    similitudeMap (1 : ℝ) (LinearIsometryEquiv.refl ℝ Euc[n]) 0 = id := funext fun x ↦ by simp
theorem similitudeMap_comp (r₁ r₂ : ℝ) (U₁ U₂ : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b₁ b₂ : Euc[n]) :
    similitudeMap r₁ U₁ b₁ ∘ similitudeMap r₂ U₂ b₂ =
      similitudeMap (r₁ * r₂) (U₂.trans U₁) (similitudeMap r₁ U₁ b₁ b₂) :=
  funext fun x ↦ by
    simp only [Function.comp_apply, similitudeMap_apply, map_add, map_smul,
      LinearIsometryEquiv.trans_apply, smul_add, mul_smul]; abel
theorem dist_similitudeMap (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b x y : Euc[n]) :
    dist (similitudeMap r U b x) (similitudeMap r U b y) = |r| * dist x y := by
  rw [similitudeMap_apply, similitudeMap_apply, dist_add_right, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_eq_abs, ← map_sub, U.norm_map, ← dist_eq_norm]

/-- Explicit inverse similitude $y \mapsto U^{-1}(r^{-1}(y - b))$ of `similitudeMap r U b`. -/
noncomputable def invSimilitudeMap (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]) :
    Euc[n] → Euc[n] := similitudeMap r⁻¹ U.symm (-(r⁻¹ • U.symm b))
lemma invSimilitudeMap_def (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]) :
    invSimilitudeMap r U b = similitudeMap r⁻¹ U.symm (-(r⁻¹ • U.symm b)) := rfl
lemma invSimilitudeMap_apply (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b y : Euc[n]) :
    invSimilitudeMap r U b y = U.symm (r⁻¹ • (y - b)) := by
  rw [invSimilitudeMap_def, similitudeMap_apply, smul_sub, map_sub, map_smul, map_smul,
    sub_eq_add_neg]
theorem similitudeMap_invSimilitudeMap {r : ℝ} (hr : r ≠ 0) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n])
    (b y : Euc[n]) : similitudeMap r U b (invSimilitudeMap r U b y) = y := by
  rw [invSimilitudeMap_apply, similitudeMap_apply, U.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ hr, one_smul, sub_add_cancel]
theorem invSimilitudeMap_similitudeMap {r : ℝ} (hr : r ≠ 0) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n])
    (b x : Euc[n]) : invSimilitudeMap r U b (similitudeMap r U b x) = x := by
  rw [invSimilitudeMap_apply, similitudeMap_apply, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hr, one_smul, U.symm_apply_apply]
/-- Homeomorphism of $\mathbb{R}^n$ induced by a nonzero Euclidean similitude
$x \mapsto r U x + b$. -/
noncomputable def similitudeHomeomorph {r : ℝ} (hr : r ≠ 0) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n])
    (b : Euc[n]) : Euc[n] ≃ₜ Euc[n] where
  toFun := similitudeMap r U b
  invFun := invSimilitudeMap r U b
  left_inv := invSimilitudeMap_similitudeMap hr U b
  right_inv := similitudeMap_invSimilitudeMap hr U b
  continuous_toFun := by rw [similitudeMap_def]; fun_prop
  continuous_invFun := by rw [invSimilitudeMap_def, similitudeMap_def]; fun_prop
theorem volume_image_linearIsometryEquiv (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (S : Set Euc[n]) :
    volume (U '' S) = volume S := by
  have himg : U '' S = U.symm.toMeasurableEquiv ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, U.symm_apply_apply],
      fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩
  rw [himg, ← U.symm.toMeasurableEquiv.map_apply S]
  exact congr_arg (fun μ : Measure Euc[n] ↦ μ S) U.symm.measurePreserving.map_eq

/-- Exact Lebesgue volume scaling $\mathrm{vol}(g(S)) = |r|^n \mathrm{vol}(S)$. -/
theorem volume_image_similitudeMap (r : ℝ) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n])
    (S : Set Euc[n]) : volume (similitudeMap r U b '' S) = ENNReal.ofReal (|r| ^ n) * volume S := by
  have himg : similitudeMap r U b '' S = (fun y ↦ y + b) '' (r • (U '' S)) := by
    ext y; simp only [mem_image, mem_smul_set, similitudeMap_apply]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨r • U x, ⟨U x, ⟨x, hx, rfl⟩, rfl⟩, hy⟩,
      fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩
  rw [himg, image_add_right, measure_preimage_add_right, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_pow, volume_image_linearIsometryEquiv]

/-- Orthogonal Euclidean similitude predicate with positive scaling ratio $r > 0$. -/
def IsEuclideanSimilarityWith (r : ℝ) (g : Euc[n] → Euc[n]) : Prop :=
  0 < r ∧ ∃ (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]), g = similitudeMap r U b
lemma isEuclideanSimilarityWith_def (r : ℝ) (g : Euc[n] → Euc[n]) :
    IsEuclideanSimilarityWith r g =
      (0 < r ∧ ∃ (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]), g = similitudeMap r U b) := rfl
@[simp, grind =] lemma isEuclideanSimilarityWith_iff {r : ℝ} {g : Euc[n] → Euc[n]} :
    IsEuclideanSimilarityWith r g ↔
      0 < r ∧ ∃ (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (b : Euc[n]), g = similitudeMap r U b := Iff.rfl
lemma IsEuclideanSimilarityWith.pos {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) : 0 < r := h.1
lemma IsEuclideanSimilarityWith.of_similitudeMap {r : ℝ} (hr : 0 < r) (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n])
    (b : Euc[n]) : IsEuclideanSimilarityWith r (similitudeMap r U b) := ⟨hr, U, b, rfl⟩
lemma IsEuclideanSimilarityWith.id : IsEuclideanSimilarityWith 1 (id : Euc[n] → Euc[n]) :=
  ⟨zero_lt_one, LinearIsometryEquiv.refl ℝ _, 0, similitudeMap_one_refl_zero.symm⟩
theorem IsEuclideanSimilarityWith.comp {r₁ r₂ : ℝ} {g₁ g₂ : Euc[n] → Euc[n]}
    (h₁ : IsEuclideanSimilarityWith r₁ g₁) (h₂ : IsEuclideanSimilarityWith r₂ g₂) :
    IsEuclideanSimilarityWith (r₁ * r₂) (g₁ ∘ g₂) := by
  rcases h₁ with ⟨hr₁, U₁, b₁, rfl⟩; rcases h₂ with ⟨hr₂, U₂, b₂, rfl⟩
  exact ⟨mul_pos hr₁ hr₂, U₂.trans U₁, similitudeMap r₁ U₁ b₁ b₂,
    similitudeMap_comp r₁ r₂ U₁ U₂ b₁ b₂⟩
theorem IsEuclideanSimilarityWith.dist_eq {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) (x y : Euc[n]) : dist (g x) (g y) = r * dist x y := by
  rcases h with ⟨hr, U, b, rfl⟩; rw [dist_similitudeMap, abs_of_pos hr]
theorem IsEuclideanSimilarityWith.bijective {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) : Function.Bijective g := by
  rcases h with ⟨hr, U, b, rfl⟩; exact (similitudeHomeomorph hr.ne' U b).bijective
lemma IsEuclideanSimilarityWith.continuous {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) : Continuous g := by
  rcases h with ⟨hr, U, b, rfl⟩; exact (similitudeHomeomorph hr.ne' U b).continuous
lemma IsEuclideanSimilarityWith.isOpenMap {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) : IsOpenMap g := by
  rcases h with ⟨hr, U, b, rfl⟩; exact (similitudeHomeomorph hr.ne' U b).isOpenMap
lemma IsEuclideanSimilarityWith.image_closure {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) (S : Set Euc[n]) : g '' closure S = closure (g '' S) := by
  rcases h with ⟨hr, U, b, rfl⟩; exact (similitudeHomeomorph hr.ne' U b).image_closure S
theorem IsEuclideanSimilarityWith.volume_image {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) (S : Set Euc[n]) :
    volume (g '' S) = ENNReal.ofReal (r ^ n) * volume S := by
  rcases h with ⟨hr, U, b, rfl⟩; rw [volume_image_similitudeMap, abs_of_pos hr]
lemma IsEuclideanSimilarityWith.isContractingSimilarity {r : ℝ} {g : Euc[n] → Euc[n]}
    (h : IsEuclideanSimilarityWith r g) (hr1 : r < 1) : Dynamics.IsContractingSimilarity r g :=
  ⟨h.pos, hr1, h.dist_eq⟩

/-- Similarity of subsets $S, T \subseteq \mathbb{R}^n$ with positive scaling ratio $r > 0$. -/
def AreSimilarSetsWith (r : ℝ) (S T : Set Euc[n]) : Prop :=
  ∃ g : Euc[n] → Euc[n], IsEuclideanSimilarityWith r g ∧ g '' S = T
lemma areSimilarSetsWith_def (r : ℝ) (S T : Set Euc[n]) :
    AreSimilarSetsWith r S T =
      (∃ g : Euc[n] → Euc[n], IsEuclideanSimilarityWith r g ∧ g '' S = T) := rfl
@[simp, grind =] lemma areSimilarSetsWith_iff {r : ℝ} {S T : Set Euc[n]} :
    AreSimilarSetsWith r S T ↔
      ∃ g : Euc[n] → Euc[n], IsEuclideanSimilarityWith r g ∧ g '' S = T := Iff.rfl
lemma AreSimilarSetsWith.nonempty_iff {r : ℝ} {S T : Set Euc[n]}
    (h : AreSimilarSetsWith r S T) : S.Nonempty ↔ T.Nonempty := by
  rcases h with ⟨_, _, rfl⟩; exact image_nonempty.symm
lemma AreSimilarSetsWith.isCompact {r : ℝ} {S T : Set Euc[n]}
    (h : AreSimilarSetsWith r S T) (hS : IsCompact S) : IsCompact T := by
  rcases h with ⟨g, hg, rfl⟩; exact hS.image hg.continuous
end EuclideanSimilitudes

/-! ### 2. Similitude Iterated Function Systems and Concrete Witnesses -/
section SimilitudeIFS
/-- Contracting orthogonal similitude IFS $f_i(x) = r_i U_i x + b_i$ on $\mathbb{R}^n$. -/
@[ext] structure SimilitudeIFS (ι : Type*) (n : ℕ) where
  /-- Contraction scaling ratio $r_i \in (0, 1)$ of branch $i$. -/
  ratio : ι → ℝ
  /-- Orthogonal linear isometry $U_i$ of branch $i$ on $\mathbb{R}^n$. -/
  ortho : ι → (Euc[n] ≃ₗᵢ[ℝ] Euc[n])
  /-- Translation vector $b_i \in \mathbb{R}^n$ of branch $i$. -/
  trans : ι → Euc[n]
  /-- Positivity $0 < r_i$ of each contraction ratio. -/
  ratio_pos : ∀ i : ι, 0 < ratio i
  /-- Strict contractivity $r_i < 1$ of each contraction ratio. -/
  ratio_lt_one : ∀ i : ι, ratio i < 1
namespace SimilitudeIFS
variable {ι : Type*} {n : ℕ} (F : SimilitudeIFS ι n)
/-- The $i$-th similitude branch $f_i(x) = r_i U_i x + b_i$ of `F`. -/
def branch (i : ι) : Euc[n] → Euc[n] := similitudeMap (F.ratio i) (F.ortho i) (F.trans i)
lemma branch_def (i : ι) : F.branch i = similitudeMap (F.ratio i) (F.ortho i) (F.trans i) := rfl
@[simp, grind =] lemma branch_apply (i : ι) (x : Euc[n]) :
    F.branch i x = F.ratio i • F.ortho i x + F.trans i := rfl
theorem isEuclideanSimilarityWith_branch (i : ι) :
    IsEuclideanSimilarityWith (F.ratio i) (F.branch i) :=
  IsEuclideanSimilarityWith.of_similitudeMap (F.ratio_pos i) (F.ortho i) (F.trans i)
theorem isContractingSimilarity_branch (i : ι) :
    Dynamics.IsContractingSimilarity (F.ratio i) (F.branch i) :=
  (F.isEuclideanSimilarityWith_branch i).isContractingSimilarity (F.ratio_lt_one i)
theorem bijective_branch (i : ι) : Function.Bijective (F.branch i) :=
  (F.isEuclideanSimilarityWith_branch i).bijective
theorem isOpenMap_branch (i : ι) : IsOpenMap (F.branch i) :=
  (F.isEuclideanSimilarityWith_branch i).isOpenMap
theorem invBranch_eq_invSimilitudeMap (i : ι) :
    invBranch F.bijective_branch i = invSimilitudeMap (F.ratio i) (F.ortho i) (F.trans i) :=
  funext fun y ↦ (F.bijective_branch i).1 <| by
    rw [F_invBranch_apply F.bijective_branch, branch_def,
      similitudeMap_invSimilitudeMap (F.ratio_pos i).ne']
@[simp] theorem invBranch_apply (i : ι) (y : Euc[n]) :
    invBranch F.bijective_branch i y = (F.ortho i).symm ((F.ratio i)⁻¹ • (y - F.trans i)) := by
  rw [invBranch_eq_invSimilitudeMap, invSimilitudeMap_apply]
theorem isEuclideanSimilarityWith_invBranch (i : ι) :
    IsEuclideanSimilarityWith (F.ratio i)⁻¹ (invBranch F.bijective_branch i) := by
  rw [invBranch_eq_invSimilitudeMap, invSimilitudeMap_def]
  exact IsEuclideanSimilarityWith.of_similitudeMap (inv_pos.mpr (F.ratio_pos i)) _ _
theorem isEuclideanSimilarityWith_wordMap (w : Dynamics.Word ι) :
    IsEuclideanSimilarityWith (Dynamics.wordProd F.ratio w) (Dynamics.wordMap F.branch w) := by
  induction w with
  | nil => simpa using IsEuclideanSimilarityWith.id
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, Dynamics.wordProd_cons]
    exact (F.isEuclideanSimilarityWith_branch i).comp ih
theorem isEuclideanSimilarityWith_invWordMap (v : Dynamics.Word ι) :
    IsEuclideanSimilarityWith (Dynamics.wordProd F.ratio v)⁻¹
      (invWordMap F.bijective_branch v) := by
  induction v with
  | nil => simpa using IsEuclideanSimilarityWith.id
  | cons i u ih =>
    rw [invWordMap_cons, Dynamics.wordProd_cons, mul_inv]
    exact (F.isEuclideanSimilarityWith_invBranch i).comp ih
theorem isEuclideanSimilarityWith_invWordMap_comp_wordMap (v w : Dynamics.Word ι) :
    IsEuclideanSimilarityWith (Dynamics.wordProd F.ratio w / Dynamics.wordProd F.ratio v)
      (invWordMap F.bijective_branch v ∘ Dynamics.wordMap F.branch w) := by
  rw [div_eq_inv_mul]
  exact (F.isEuclideanSimilarityWith_invWordMap v).comp (F.isEuclideanSimilarityWith_wordMap w)
theorem isHyperbolicIFS_branch [Finite ι] : Dynamics.IsHyperbolicIFS F.branch :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity F.isContractingSimilarity_branch
theorem satisfiesOSC_iff_satisfiesUnboundedOSC [Finite ι] :
    Dynamics.SatisfiesOSC F.branch ↔ SatisfiesUnboundedOSC F.branch :=
  ⟨satisfiesUnboundedOSC_of_satisfiesOSC,
    satisfiesOSC_of_satisfiesUnboundedOSC F.isHyperbolicIFS_branch F.isOpenMap_branch⟩
/-- The unique nonempty compact Hutchinson attractor $A \subseteq \mathbb{R}^n$ of `F`. -/
noncomputable def attractor [Finite ι] [Nonempty ι] : Set Euc[n] :=
  (F.isHyperbolicIFS_branch.attractor : Set Euc[n])
lemma attractor_def [Finite ι] [Nonempty ι] :
    F.attractor = (F.isHyperbolicIFS_branch.attractor : Set Euc[n]) := rfl
theorem isCompact_attractor [Finite ι] [Nonempty ι] : IsCompact F.attractor :=
  F.isHyperbolicIFS_branch.attractor.isCompact
theorem nonempty_attractor [Finite ι] [Nonempty ι] : F.attractor.Nonempty :=
  F.isHyperbolicIFS_branch.attractor.nonempty
theorem isInvariantSet_attractor [Finite ι] [Nonempty ι] : IsInvariantSet F.branch F.attractor :=
  Papers.arxiv_2302_10372.isInvariantSet_attractor F.isHyperbolicIFS_branch
@[simp] theorem iUnion_image_branch_attractor [Finite ι] [Nonempty ι] :
    (⋃ i : ι, F.branch i '' F.attractor) = F.attractor :=
  F.isInvariantSet_attractor.iUnion_image_eq
/-- Maximum contraction ratio $r_{\max} = \max_i r_i \in (0, 1)$. -/
noncomputable def maxRatio [Fintype ι] [Nonempty ι] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty F.ratio
/-- Minimum contraction ratio $r_{\min} = \min_i r_i \in (0, 1)$. -/
noncomputable def minRatio [Fintype ι] [Nonempty ι] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty F.ratio
lemma ratio_le_maxRatio [Fintype ι] [Nonempty ι] (i : ι) : F.ratio i ≤ F.maxRatio :=
  Finset.le_sup' F.ratio (Finset.mem_univ i)
lemma minRatio_le_ratio [Fintype ι] [Nonempty ι] (i : ι) : F.minRatio ≤ F.ratio i :=
  Finset.inf'_le F.ratio (Finset.mem_univ i)
lemma minRatio_pos [Fintype ι] [Nonempty ι] : 0 < F.minRatio :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ F.ratio_pos i
lemma minRatio_le_maxRatio [Fintype ι] [Nonempty ι] : F.minRatio ≤ F.maxRatio :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (F.minRatio_le_ratio i₀).trans (F.ratio_le_maxRatio i₀)
lemma maxRatio_pos [Fintype ι] [Nonempty ι] : 0 < F.maxRatio :=
  F.minRatio_pos.trans_le F.minRatio_le_maxRatio
lemma maxRatio_lt_one [Fintype ι] [Nonempty ι] : F.maxRatio < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ F.ratio_lt_one i
/-- Logarithmic ratio exponent $a_i = \log r_i / \log r_{\max} \ge 1$. -/
noncomputable def ratioExp [Fintype ι] [Nonempty ι] (i : ι) : ℝ :=
  Real.log (F.ratio i) / Real.log F.maxRatio
/-- Maximum logarithmic ratio exponent $a_{\max} = \log r_{\min} / \log r_{\max}$. -/
noncomputable def maxRatioExp [Fintype ι] [Nonempty ι] : ℝ :=
  Real.log F.minRatio / Real.log F.maxRatio
lemma ratioExp_def [Fintype ι] [Nonempty ι] (i : ι) :
    F.ratioExp i = Real.log (F.ratio i) / Real.log F.maxRatio := rfl
lemma maxRatioExp_def [Fintype ι] [Nonempty ι] :
    F.maxRatioExp = Real.log F.minRatio / Real.log F.maxRatio := rfl
theorem one_le_ratioExp [Fintype ι] [Nonempty ι] (i : ι) : 1 ≤ F.ratioExp i := by
  rw [ratioExp_def, le_div_iff_of_neg (Real.log_neg F.maxRatio_pos F.maxRatio_lt_one), one_mul]
  exact Real.log_le_log (F.ratio_pos i) (F.ratio_le_maxRatio i)
theorem ratioExp_le_maxRatioExp [Fintype ι] [Nonempty ι] (i : ι) :
    F.ratioExp i ≤ F.maxRatioExp := by
  rw [ratioExp_def, maxRatioExp_def,
    div_le_div_right_of_neg (Real.log_neg F.maxRatio_pos F.maxRatio_lt_one)]
  exact Real.log_le_log F.minRatio_pos (F.minRatio_le_ratio i)
@[simp] theorem maxRatio_rpow_ratioExp [Fintype ι] [Nonempty ι] (i : ι) :
    F.maxRatio ^ F.ratioExp i = F.ratio i := by
  rw [Real.rpow_def_of_pos F.maxRatio_pos, ratioExp_def,
    mul_div_cancel₀ _ (Real.log_neg F.maxRatio_pos F.maxRatio_lt_one).ne,
    Real.exp_log (F.ratio_pos i)]
@[simp] theorem maxRatio_rpow_maxRatioExp [Fintype ι] [Nonempty ι] :
    F.maxRatio ^ F.maxRatioExp = F.minRatio := by
  rw [Real.rpow_def_of_pos F.maxRatio_pos, maxRatioExp_def,
    mul_div_cancel₀ _ (Real.log_neg F.maxRatio_pos F.maxRatio_lt_one).ne,
    Real.exp_log F.minRatio_pos]
/-- Additive word exponent $\eta(w) = \sum_s a_{w_s}$. -/
noncomputable def wordEta [Fintype ι] [Nonempty ι] (w : Dynamics.Word ι) : ℝ :=
  (w.map F.ratioExp).sum
/-- Strict-prefix additive word exponent $\eta^-(w) = \eta(w.\mathrm{dropLast})$. -/
noncomputable def wordEtaMinus [Fintype ι] [Nonempty ι] (w : Dynamics.Word ι) : ℝ :=
  F.wordEta w.dropLast
lemma wordEta_def [Fintype ι] [Nonempty ι] (w : Dynamics.Word ι) :
    F.wordEta w = (w.map F.ratioExp).sum := rfl
lemma wordEtaMinus_def [Fintype ι] [Nonempty ι] (w : Dynamics.Word ι) :
    F.wordEtaMinus w = F.wordEta w.dropLast := rfl
@[simp, grind =] lemma wordEta_nil [Fintype ι] [Nonempty ι] : F.wordEta [] = 0 := rfl
@[simp, grind =] lemma wordEta_cons [Fintype ι] [Nonempty ι] (i : ι) (w : Dynamics.Word ι) :
    F.wordEta (i :: w) = F.ratioExp i + F.wordEta w := by simp [wordEta_def]
@[simp, grind =] lemma wordEta_append [Fintype ι] [Nonempty ι] (w₁ w₂ : Dynamics.Word ι) :
    F.wordEta (w₁ ++ w₂) = F.wordEta w₁ + F.wordEta w₂ := by simp [wordEta_def]
@[simp] theorem maxRatio_rpow_wordEta [Fintype ι] [Nonempty ι] (w : Dynamics.Word ι) :
    F.maxRatio ^ F.wordEta w = Dynamics.wordProd F.ratio w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordEta_cons, Real.rpow_add F.maxRatio_pos, maxRatio_rpow_ratioExp, ih,
      Dynamics.wordProd_cons]
end SimilitudeIFS
/-- Homothety `SimilitudeIFS` on `EuclideanSpace ℝ (Fin n)` with branches $f_j(x) = r x + b_j$. -/
noncomputable def homothetySimilitudeIFS {ι : Type*} {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) : SimilitudeIFS ι n :=
  ⟨fun _ ↦ r, fun _ ↦ LinearIsometryEquiv.refl ℝ Euc[n], b, fun _ ↦ hr0, fun _ ↦ hr1⟩
@[grind =] lemma homothetySimilitudeIFS_branch_apply {ι : Type*} {n : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (b : ι → Euc[n]) (i : ι) (x : Euc[n]) :
    (homothetySimilitudeIFS hr0 hr1 b).branch i x = r • x + b i := rfl
/-- Concrete $2^n$-branch dyadic cube `SimilitudeIFS` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def dyadicCubeSimilitudeIFS (n : ℕ) : SimilitudeIFS (Fin n → Fin 2) n :=
  homothetySimilitudeIFS (r := 1 / 2) (by norm_num) (by norm_num)
    (fun ε ↦ WithLp.toLp 2 (fun k : Fin n ↦ ((ε k : ℕ) : ℝ) / 2))
lemma dyadicCubeSimilitudeIFS_branch_coord (n : ℕ) (ε : Fin n → Fin 2) (x : Euc[n])
    (k : Fin n) :
    (dyadicCubeSimilitudeIFS n).branch ε x k = (1 / 2 : ℝ) * x k + ((ε k : ℕ) : ℝ) / 2 := by
  dsimp only [dyadicCubeSimilitudeIFS]; rw [homothetySimilitudeIFS_branch_apply]; simp [one_div]
private def openUnitCube (n : ℕ) : Set Euc[n] := {x | ∀ k : Fin n, x k ∈ Ioo (0 : ℝ) 1}
private lemma openUnitCube_props (n : ℕ) :
    IsOpen (openUnitCube n) ∧ Bornology.IsBounded (openUnitCube n) ∧ (openUnitCube n).Nonempty := by
  refine ⟨?_, ?_,
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)), fun _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩
  · have heq : openUnitCube n = ⋂ k : Fin n, (fun x : Euc[n] ↦ x k) ⁻¹' Ioo 0 1 := by
      ext x; simp [openUnitCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)
  · refine (Metric.isBounded_closedBall (x := (0 : Euc[n])) (r := n)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, ?_⟩
    calc ∑ k : Fin n, ‖x k‖ ^ 2
        ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have hxk := hx k; rw [Real.norm_eq_abs, sq_abs]; nlinarith [hxk.1, hxk.2]
      _ = (n : ℝ) := by simp
      _ ≤ (n : ℝ) ^ 2 := by
          rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
          · simp
          · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
            nlinarith

/-- `dyadicCubeSimilitudeIFS n` satisfies `Dynamics.SatisfiesOSC` for every $n \in \mathbb{N}$. -/
theorem satisfiesOSC_dyadicCubeSimilitudeIFS (n : ℕ) :
    Dynamics.SatisfiesOSC (dyadicCubeSimilitudeIFS n).branch := by
  obtain ⟨hO, hB, hN⟩ := openUnitCube_props n
  refine ⟨openUnitCube n, hO, hB, hN, ?_, ?_⟩
  · rintro ε _ ⟨x, hx, rfl⟩ k; rw [dyadicCubeSimilitudeIFS_branch_coord]; have hxk := hx k
    rcases Fin.exists_fin_two.mp ⟨ε k, rfl⟩ with h0 | h0 <;> rw [h0] <;> norm_num <;>
      constructor <;> linarith [hxk.1, hxk.2]
  · intro ε₁ ε₂ hne; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin n, ε₁ k ≠ ε₂ k := by by_contra! hall; exact hne (funext hall)
    have heq := congr_arg (fun z : Euc[n] ↦ z k) hxy
    simp only [dyadicCubeSimilitudeIFS_branch_coord] at heq; have hxk := hx k; have hyk := hy k
    rcases Fin.exists_fin_two.mp ⟨ε₁ k, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨ε₂ k, rfl⟩ with h2 | h2
    · exact hk (h1.trans h2.symm)
    · rw [h1, h2] at heq; norm_num at heq; linarith [hxk.2, hyk.1]
    · rw [h1, h2] at heq; norm_num at heq; linarith [hxk.1, hyk.2]
    · exact hk (h1.trans h2.symm)

/-- Orthogonal point-reflection isometry $x \mapsto -x$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def negLinearIsometryEquiv (n : ℕ) : Euc[n] ≃ₗᵢ[ℝ] Euc[n] :=
  LinearIsometryEquiv.neg ℝ
@[simp] lemma negLinearIsometryEquiv_apply (n : ℕ) (x : Euc[n]) :
    negLinearIsometryEquiv n x = -x := rfl

/-- Concrete unequal-ratio orthogonal-reflection `SimilitudeIFS` on
`EuclideanSpace ℝ (Fin (n + 1))` with ratios $1/3$ and $1/4$ and reflection $-I$ on branch $1$. -/
noncomputable def cantorReflectionSimilitudeIFS (n : ℕ) : SimilitudeIFS (Fin 2) (n + 1) where
  ratio i := if i = 0 then 1 / 3 else 1 / 4
  ortho i := if i = 0 then LinearIsometryEquiv.refl ℝ _ else negLinearIsometryEquiv (n + 1)
  trans i := if i = 0 then 0 else WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  ratio_pos := by intro i; split_ifs <;> norm_num
  ratio_lt_one := by intro i; split_ifs <;> norm_num

lemma cantorReflectionSimilitudeIFS_branch_zero_coord (n : ℕ) (x : Euc[n + 1]) (k : Fin (n + 1)) :
    (cantorReflectionSimilitudeIFS n).branch 0 x k = (1 / 3 : ℝ) * x k := by
  simp [cantorReflectionSimilitudeIFS, SimilitudeIFS.branch_apply]

lemma cantorReflectionSimilitudeIFS_branch_one_coord (n : ℕ) (x : Euc[n + 1]) (k : Fin (n + 1)) :
    (cantorReflectionSimilitudeIFS n).branch 1 x k = -(1 / 4 : ℝ) * x k + 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cantorReflectionSimilitudeIFS, SimilitudeIFS.branch_apply, h10, ↓reduceIte,
    negLinearIsometryEquiv_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- `cantorReflectionSimilitudeIFS n` satisfies `Dynamics.SatisfiesOSC` for all $n \in
\mathbb{N}$. -/
theorem satisfiesOSC_cantorReflectionSimilitudeIFS (n : ℕ) :
    Dynamics.SatisfiesOSC (cantorReflectionSimilitudeIFS n).branch := by
  obtain ⟨hO, hB, hN⟩ := openUnitCube_props (n + 1)
  refine ⟨openUnitCube (n + 1), hO, hB, hN, ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩ k; have hxk := hx k
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [cantorReflectionSimilitudeIFS_branch_zero_coord]
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    · rw [cantorReflectionSimilitudeIFS_branch_one_coord]
      exact ⟨by linarith [hxk.2], by linarith [hxk.1]⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hx0 := hx 0; have hy0 := hy 0
    have heq := congr_arg (fun z : Euc[n + 1] ↦ z 0) hxy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact hij rfl
    · rw [cantorReflectionSimilitudeIFS_branch_one_coord,
        cantorReflectionSimilitudeIFS_branch_zero_coord] at heq; linarith [hx0.2, hy0.2]
    · rw [cantorReflectionSimilitudeIFS_branch_zero_coord,
        cantorReflectionSimilitudeIFS_branch_one_coord] at heq; linarith [hx0.2, hy0.2]
    · exact hij rfl

end SimilitudeIFS

/-! ### 3. Blowup Levels and Fractal Blowups -/
section FractalBlowup
namespace SimilitudeIFS
variable {ι : Type*} {n : ℕ} (F : SimilitudeIFS ι n)

/-- The $j$-th blowup level $A_j = f_{-\mathbf{k}|j}(A)$ of `F.attractor` along $\mathbf{k}$. -/
noncomputable def blowupLevel [Finite ι] [Nonempty ι] (k : ℕ → ι) (j : ℕ) : Set Euc[n] :=
  invWordMap F.bijective_branch (Dynamics.seqRestrict k j) '' F.attractor
lemma blowupLevel_def [Finite ι] [Nonempty ι] (k : ℕ → ι) (j : ℕ) :
    F.blowupLevel k j = invWordMap F.bijective_branch (Dynamics.seqRestrict k j) '' F.attractor :=
  rfl
@[simp, grind =] theorem blowupLevel_zero [Finite ι] [Nonempty ι] (k : ℕ → ι) :
    F.blowupLevel k 0 = F.attractor := by simp [blowupLevel_def]
theorem areSimilarSetsWith_blowupLevel [Finite ι] [Nonempty ι] (k : ℕ → ι) (j : ℕ) :
    AreSimilarSetsWith (Dynamics.wordProd F.ratio (Dynamics.seqRestrict k j))⁻¹
      F.attractor (F.blowupLevel k j) :=
  ⟨invWordMap F.bijective_branch (Dynamics.seqRestrict k j),
    F.isEuclideanSimilarityWith_invWordMap _, rfl⟩
/-- Monotone nesting $A = A_0 \subseteq A_1 \subseteq A_2 \subseteq \dots$ of $A_j$. -/
theorem monotone_blowupLevel [Finite ι] [Nonempty ι] (k : ℕ → ι) : Monotone (F.blowupLevel k) :=
  monotone_image_invWordMap_seqRestrict F.bijective_branch k F.isInvariantSet_attractor

/-- The Strichartz fractal blowup $\mathcal{A}(\mathbf{k}) = \bigcup_{j=1}^\infty
f_{-\mathbf{k}|j}(A)$ along $\mathbf{k} : \mathbb{N} \to \iota$. -/
noncomputable def fractalBlowup [Finite ι] [Nonempty ι] (k : ℕ → ι) : Set Euc[n] :=
  ⋃ j : ℕ, F.blowupLevel k (j + 1)
lemma fractalBlowup_def [Finite ι] [Nonempty ι] (k : ℕ → ι) :
    F.fractalBlowup k = ⋃ j : ℕ, F.blowupLevel k (j + 1) := rfl
theorem fractalBlowup_eq_iUnion_nat [Finite ι] [Nonempty ι] (k : ℕ → ι) :
    F.fractalBlowup k = ⋃ j : ℕ, F.blowupLevel k j := by
  refine Subset.antisymm (iUnion_subset fun j ↦ subset_iUnion (F.blowupLevel k) (j + 1))
    (iUnion_subset fun j ↦ ?_)
  cases j with
  | zero =>
    exact (F.monotone_blowupLevel k (Nat.zero_le 1)).trans
      (subset_iUnion (fun m : ℕ ↦ F.blowupLevel k (m + 1)) 0)
  | succ m => exact subset_iUnion (fun m : ℕ ↦ F.blowupLevel k (m + 1)) m
theorem mem_fractalBlowup_iff [Finite ι] [Nonempty ι] {k : ℕ → ι} {x : Euc[n]} :
    x ∈ F.fractalBlowup k ↔
      ∃ j : ℕ, 1 ≤ j ∧
        Dynamics.wordMap F.branch (Dynamics.seqRestrict k j).reverse x ∈ F.attractor := by
  rw [fractalBlowup_def, mem_iUnion]
  refine ⟨fun ⟨m, hx⟩ ↦ ⟨m + 1, Nat.le_add_left 1 m,
    (mem_image_invWordMap_iff F.bijective_branch).mp hx⟩, fun ⟨j, hj, hx⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
  exact ⟨m, (mem_image_invWordMap_iff F.bijective_branch).mpr hx⟩
end SimilitudeIFS
end FractalBlowup

/-! ### 4. Equal-Ratio and General Stopping-Time Piece Collections -/
section StoppingCollections

theorem disjoint_wordMap_image_of_not_prefix {ι X : Type*} {F : ι → X → X} {O : Set X}
    (hmaps : ∀ i : ι, F i '' O ⊆ O)
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O)))
    (hinj : ∀ i : ι, Function.Injective (F i))
    {w₁ w₂ : Dynamics.Word ι} (h₁₂ : ¬ w₁ <+: w₂) (h₂₁ : ¬ w₂ <+: w₁) :
    Disjoint (Dynamics.wordMap F w₁ '' O) (Dynamics.wordMap F w₂ '' O) := by
  induction w₁ generalizing w₂ with
  | nil => exact (h₁₂ List.nil_prefix).elim
  | cons a u₁ ih =>
    cases w₂ with
    | nil => exact (h₂₁ List.nil_prefix).elim
    | cons b u₂ =>
      rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, image_comp, image_comp]
      by_cases hab : a = b
      · subst hab
        exact disjoint_image_of_injective (hinj a)
          (ih (fun ⟨t, ht⟩ ↦ h₁₂ ⟨t, by simp [ht]⟩) (fun ⟨t, ht⟩ ↦ h₂₁ ⟨t, by simp [ht]⟩))
      · have hu₁ := Dynamics.ifsCell_subset_of_mapsTo hmaps u₁
        have hu₂ := Dynamics.ifsCell_subset_of_mapsTo hmaps u₂
        rw [Dynamics.ifsCell_def] at hu₁ hu₂
        exact (hdisj hab).mono (image_mono hu₁) (image_mono hu₂)

namespace SimilitudeIFS
variable {ι : Type*} {n : ℕ} (F : SimilitudeIFS ι n)

/-- Composite blowup piece map $g_{k, l, w} = f_{-\mathbf{k}|l} \circ f_w$. -/
noncomputable def blowupCellMap (k : ℕ → ι) (l : ℕ) (w : Dynamics.Word ι) : Euc[n] → Euc[n] :=
  invWordMap F.bijective_branch (Dynamics.seqRestrict k l) ∘ Dynamics.wordMap F.branch w
lemma blowupCellMap_def (k : ℕ → ι) (l : ℕ) (w : Dynamics.Word ι) :
    F.blowupCellMap k l w =
      invWordMap F.bijective_branch (Dynamics.seqRestrict k l) ∘ Dynamics.wordMap F.branch w := rfl
@[simp] lemma blowupCellMap_zero_nil (k : ℕ → ι) : F.blowupCellMap k 0 [] = id :=
  funext fun x ↦ by simp [blowupCellMap_def]
@[simp] theorem blowupCellMap_succ_cons (k : ℕ → ι) (l : ℕ) (w : Dynamics.Word ι) :
    F.blowupCellMap k (l + 1) (k l :: w) = F.blowupCellMap k l w :=
  funext fun x ↦ by
    simp only [blowupCellMap_def, Function.comp_apply, Dynamics.wordMap_cons,
      invWordMap_seqRestrict_succ_F_apply]

/-- Equal-ratio collection $\Pi_S(\mathbf{k}|l) = \{f_{-\mathbf{k}|l}(f_{\mathbf{m}|l}(S))\}$. -/
def equalRatioCollection (S : Set Euc[n]) (k : ℕ → ι) (l : ℕ) : Set (Set Euc[n]) :=
  {G | ∃ m : ℕ → ι, F.blowupCellMap k l (Dynamics.seqRestrict m l) '' S = G}
theorem equalRatioCollection_eq_image_wordsOfLength [Nonempty ι] (S : Set Euc[n]) (k : ℕ → ι)
    (l : ℕ) : F.equalRatioCollection S k l =
      (fun w ↦ F.blowupCellMap k l w '' S) '' Dynamics.wordsOfLength ι l := by
  ext G; simp only [equalRatioCollection, Set.mem_ofPred_eq, mem_image,
    Dynamics.mem_wordsOfLength_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨Dynamics.seqRestrict m l, Dynamics.length_seqRestrict m l, hm⟩, ?_⟩
  rintro ⟨w, rfl, rfl⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨Dynamics.seqAppendWord w (fun _ ↦ i₀), by rw [Dynamics.seqRestrict_seqAppendWord]⟩
theorem monotone_equalRatioCollection [Nonempty ι] (S : Set Euc[n]) (k : ℕ → ι) :
    Monotone (F.equalRatioCollection S k) := by
  refine monotone_nat_of_le_succ fun l ↦ ?_
  rw [equalRatioCollection_eq_image_wordsOfLength, equalRatioCollection_eq_image_wordsOfLength]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨k l :: w, by simpa using hw, by dsimp only; rw [blowupCellMap_succ_cons]⟩
theorem sUnion_equalRatioCollection_attractor [Finite ι] [Nonempty ι] (k : ℕ → ι) (l : ℕ) :
    ⋃₀ F.equalRatioCollection F.attractor k l = F.blowupLevel k l := by
  rw [equalRatioCollection_eq_image_wordsOfLength, sUnion_image, blowupLevel_def]
  have hcell : (⋃ w ∈ Dynamics.wordsOfLength ι l, Dynamics.wordMap F.branch w '' F.attractor) =
      F.attractor := by
    simpa only [Dynamics.ifsCell_def] using
      (Dynamics.attractor_eq_iUnion_ifsCell F.iUnion_image_branch_attractor.symm l).symm
  simp_rw [blowupCellMap_def, image_comp, ← image_iUnion₂, hcell]
theorem blowupLevel_eq_biUnion_equalRatioCollection [Finite ι] [Nonempty ι] (k : ℕ → ι)
    {l : ℕ} (hl : 1 ≤ l) :
    F.blowupLevel k l = ⋃ j ∈ Icc 1 l, ⋃₀ F.equalRatioCollection F.attractor k j := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun j hj ↦ ?_)
  · rw [← F.sUnion_equalRatioCollection_attractor k l]
    exact subset_biUnion_of_mem (u := fun j ↦ ⋃₀ F.equalRatioCollection F.attractor k j)
      (mem_Icc.mpr ⟨hl, le_rfl⟩)
  · rw [F.sUnion_equalRatioCollection_attractor k j]
    exact F.monotone_blowupLevel k (mem_Icc.mp hj).2

private lemma injOn_blowupCellMap_image_wordsOfLength {O : Set Euc[n]} (hO_ne : O.Nonempty)
    (hO_maps : ∀ i : ι, F.branch i '' O ⊆ O)
    (hO_disj : Pairwise (fun i j ↦ Disjoint (F.branch i '' O) (F.branch j '' O)))
    (k : ℕ → ι) (m : ℕ) :
    InjOn (fun w ↦ F.blowupCellMap k m w '' O) (Dynamics.wordsOfLength ι m) := by
  intro w₁ hw₁ w₂ hw₂ heq; dsimp only at heq; by_contra hne
  have hdisj := disjoint_wordMap_image_of_length_eq hO_maps hO_disj
    (fun i ↦ (F.bijective_branch i).1) (hw₁.trans hw₂.symm) hne
  have hdisj' : Disjoint (F.blowupCellMap k m w₁ '' O) (F.blowupCellMap k m w₂ '' O) := by
    rw [blowupCellMap_def, blowupCellMap_def, image_comp, image_comp]
    exact disjoint_image_of_injective (bijective_invWordMap F.bijective_branch _).1 hdisj
  rw [heq, disjoint_self] at hdisj'; exact (hO_ne.image _).ne_empty hdisj'

/-- Explicit formula for $\Pi_O(\mathbf{k}|(l+1)) \setminus \Pi_O(\mathbf{k}|l)$ under OSC. -/
theorem equalRatioCollection_succ_diff_eq [Nonempty ι] {O : Set Euc[n]} (hO_ne : O.Nonempty)
    (hO_maps : ∀ i : ι, F.branch i '' O ⊆ O)
    (hO_disj : Pairwise (fun i j ↦ Disjoint (F.branch i '' O) (F.branch j '' O)))
    (k : ℕ → ι) (l : ℕ) :
    F.equalRatioCollection O k (l + 1) \ F.equalRatioCollection O k l =
      (fun w ↦ F.blowupCellMap k (l + 1) w '' O) ''
        {w ∈ Dynamics.wordsOfLength ι (l + 1) | w.head? ≠ some (k l)} := by
  rw [equalRatioCollection_eq_image_wordsOfLength, equalRatioCollection_eq_image_wordsOfLength]
  have hinj := F.injOn_blowupCellMap_image_wordsOfLength hO_ne hO_maps hO_disj k (l + 1)
  ext G; simp only [Set.mem_sdiff, mem_image, Set.mem_ofPred_eq, Dynamics.mem_wordsOfLength_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hnot⟩; refine ⟨w, ⟨hw, fun hhead ↦ hnot ?_⟩, rfl⟩
    cases w with
    | nil => simp at hw
    | cons a u =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      exact ⟨u, Nat.succ.inj hw, by rw [blowupCellMap_succ_cons]⟩
  · rintro ⟨w, ⟨hw, hhead⟩, rfl⟩; refine ⟨⟨w, hw, rfl⟩, fun ⟨u, hu, heq⟩ ↦ hhead ?_⟩
    have hw_eq : w = k l :: u := hinj hw (by simpa using hu)
      (by dsimp only; rw [blowupCellMap_succ_cons, heq])
    simp [hw_eq]

/-- Exact cardinality $|\Pi_O(\mathbf{k}|(l+1)) \setminus \Pi_O(\mathbf{k}|l)| =
|\iota|^l (|\iota| - 1)$ under OSC. -/
theorem ncard_equalRatioCollection_succ_diff [Fintype ι] [Nonempty ι] {O : Set Euc[n]}
    (hO_ne : O.Nonempty) (hO_maps : ∀ i : ι, F.branch i '' O ⊆ O)
    (hO_disj : Pairwise (fun i j ↦ Disjoint (F.branch i '' O) (F.branch j '' O)))
    (k : ℕ → ι) (l : ℕ) :
    (F.equalRatioCollection O k (l + 1) \ F.equalRatioCollection O k l).ncard =
      Fintype.card ι ^ l * (Fintype.card ι - 1) := by
  classical
  rw [F.equalRatioCollection_succ_diff_eq hO_ne hO_maps hO_disj k l]
  let W_eq := (Dynamics.wordsOfLengthFinset ι l).image (fun u ↦ k l :: u)
  let W := Dynamics.wordsOfLengthFinset ι (l + 1) \ W_eq
  have hW_coe : (W : Set (Dynamics.Word ι)) =
      {w ∈ Dynamics.wordsOfLength ι (l + 1) | w.head? ≠ some (k l)} := by
    ext w; simp only [W, W_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image,
      Dynamics.mem_wordsOfLengthFinset_iff, Set.mem_ofPred_eq, Dynamics.mem_wordsOfLength_iff]
    refine and_congr_right fun hw ↦ ⟨fun hnot hhead ↦ hnot ?_, fun hhead ⟨u, _, hwu⟩ ↦
      hhead (by simp [← hwu])⟩
    cases w with
    | nil => simp at hw
    | cons a u =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨u, Nat.succ.inj hw, by rw [hhead]⟩
  have hinj : InjOn (fun w ↦ F.blowupCellMap k (l + 1) w '' O) (W : Set (Dynamics.Word ι)) :=
    (F.injOn_blowupCellMap_image_wordsOfLength hO_ne hO_maps hO_disj k (l + 1)).mono
      fun w hw ↦ ((Set.ext_iff.mp hW_coe w).mp hw).1
  have hsub : W_eq ⊆ Dynamics.wordsOfLengthFinset ι (l + 1) := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; simp_all
  rw [← hW_coe, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_sdiff_of_subset hsub,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
    Dynamics.card_wordsOfLengthFinset, Dynamics.card_wordsOfLengthFinset, pow_succ, Nat.mul_sub,
    mul_one]

/-- Level-$l$ prefix contraction product $u_l = r_{\mathbf{k}|l} \in (0, 1]$. -/
def blowupScale (k : ℕ → ι) (l : ℕ) : ℝ := Dynamics.wordProd F.ratio (Dynamics.seqRestrict k l)
@[simp] lemma blowupScale_zero (k : ℕ → ι) : F.blowupScale k 0 = 1 := rfl
lemma blowupScale_succ (k : ℕ → ι) (l : ℕ) :
    F.blowupScale k (l + 1) = F.blowupScale k l * F.ratio (k l) := by
  rw [blowupScale, Dynamics.seqRestrict_succ_append, Dynamics.wordProd_append,
    Dynamics.wordProd_singleton, blowupScale]
lemma blowupScale_pos (k : ℕ → ι) (l : ℕ) : 0 < F.blowupScale k l :=
  Dynamics.wordProd_pos F.ratio_pos _
lemma blowupScale_le_one (k : ℕ → ι) (l : ℕ) : F.blowupScale k l ≤ 1 := by
  simpa [blowupScale] using Dynamics.wordProd_take_le (fun i ↦ (F.ratio_pos i).le)
    (fun i ↦ (F.ratio_lt_one i).le) (Dynamics.seqRestrict k l) 0
lemma blowupScale_lt_one_of_pos (k : ℕ → ι) {l : ℕ} (hl : 1 ≤ l) : F.blowupScale k l < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
  rw [blowupScale_succ]
  exact (mul_le_of_le_one_left (F.ratio_pos _).le (F.blowupScale_le_one k m)).trans_lt
    (F.ratio_lt_one _)
lemma blowupScale_mem_Ioc (k : ℕ → ι) (l : ℕ) : F.blowupScale k l ∈ Ioc (0 : ℝ) 1 :=
  ⟨F.blowupScale_pos k l, F.blowupScale_le_one k l⟩
lemma blowupScale_mem_Ioo_of_pos (k : ℕ → ι) {l : ℕ} (hl : 1 ≤ l) :
    F.blowupScale k l ∈ Ioo (0 : ℝ) 1 := ⟨F.blowupScale_pos k l, F.blowupScale_lt_one_of_pos k hl⟩
/-- Stopping-word condition $\eta^-(w) < \eta(\mathbf{k}|l) \le \eta(w)$ for $l \ge 1$. -/
theorem mem_stoppingWords_blowupScale_iff_wordEta [Fintype ι] [Nonempty ι] (k : ℕ → ι)
    {l : ℕ} (hl : 1 ≤ l) (w : Dynamics.Word ι) :
    w ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k l) ↔
      w ≠ [] ∧ F.wordEtaMinus w < F.wordEta (Dynamics.seqRestrict k l) ∧
        F.wordEta (Dynamics.seqRestrict k l) ≤ F.wordEta w := by
  rw [Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one
    (F.blowupScale_mem_Ioo_of_pos k hl) w, blowupScale,
    ← F.maxRatio_rpow_wordEta w, ← F.maxRatio_rpow_wordEta (Dynamics.seqRestrict k l),
    ← F.maxRatio_rpow_wordEta w.dropLast, ← wordEtaMinus_def,
    Real.rpow_le_rpow_left_iff_of_base_lt_one F.maxRatio_pos F.maxRatio_lt_one,
    Real.rpow_lt_rpow_left_iff_of_base_lt_one F.maxRatio_pos F.maxRatio_lt_one]; tauto
/-- Strichartz stopping-time collection $\Pi_S(\mathbf{k}|l)$ at blowup level $l$. -/
noncomputable def stoppingCollection [Fintype ι] (S : Set Euc[n]) (k : ℕ → ι) (l : ℕ) :
    Set (Set Euc[n]) :=
  (fun m ↦ F.blowupCellMap k l m '' S) ''
    (Dynamics.stoppingWords F.ratio (F.blowupScale k l) : Set (Dynamics.Word ι))
/-- Total Strichartz stopping-time collection
$\Pi_S(\mathbf{k}) = \bigcup_{l \ge 1} \Pi_S(\mathbf{k}|l)$. -/
noncomputable def stoppingCollectionTotal [Fintype ι] (S : Set Euc[n]) (k : ℕ → ι) :
    Set (Set Euc[n]) := ⋃ l : ℕ, F.stoppingCollection S k (l + 1)
@[simp] lemma stoppingCollection_zero [Fintype ι] (S : Set Euc[n]) (k : ℕ → ι) :
    F.stoppingCollection S k 0 = {S} := by simp [stoppingCollection]
theorem stoppingWords_blowupScale_eq_wordsOfLengthFinset_of_const_ratio [Fintype ι] [Nonempty ι]
    {r : ℝ} (hr : ∀ i : ι, F.ratio i = r) (k : ℕ → ι) (l : ℕ) :
    Dynamics.stoppingWords F.ratio (F.blowupScale k l) = Dynamics.wordsOfLengthFinset ι l := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr0 : 0 < r := hr i₀ ▸ F.ratio_pos i₀; have hr1 : r < 1 := hr i₀ ▸ F.ratio_lt_one i₀
  have hprod : ∀ w : Dynamics.Word ι, Dynamics.wordProd F.ratio w = r ^ w.length := fun w ↦ by
    rw [show F.ratio = fun _ ↦ r from funext hr, Dynamics.wordProd_const]
  cases l with
  | zero => ext w; simp [Dynamics.wordsOfLengthFinset_zero]
  | succ m =>
    ext w; rw [Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one
      (F.blowupScale_mem_Ioo_of_pos k (Nat.le_add_left 1 m)) w,
      Dynamics.mem_wordsOfLengthFinset_iff, blowupScale, hprod, hprod, hprod,
      Dynamics.length_seqRestrict, List.length_dropLast]
    refine ⟨fun ⟨hne, hle, hgt⟩ ↦ ?_, fun hlen ↦ ⟨by intro h; simp [h] at hlen, by rw [hlen], ?_⟩⟩
    · have hwpos := List.length_pos_of_ne_nil hne
      have h1 := (pow_le_pow_iff_right_of_lt_one₀ hr0 hr1).mp hle
      have h2 := (pow_lt_pow_iff_right_of_lt_one₀ hr0 hr1).mp hgt; omega
    · rw [hlen, Nat.add_sub_cancel]; exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 (Nat.lt_succ_self m)
theorem stoppingCollection_eq_equalRatioCollection_of_const_ratio [Fintype ι] [Nonempty ι]
    {r : ℝ} (hr : ∀ i : ι, F.ratio i = r) (S : Set Euc[n]) (k : ℕ → ι) (l : ℕ) :
    F.stoppingCollection S k l = F.equalRatioCollection S k l := by
  rw [stoppingCollection, F.stoppingWords_blowupScale_eq_wordsOfLengthFinset_of_const_ratio hr,
    Dynamics.coe_wordsOfLengthFinset, equalRatioCollection_eq_image_wordsOfLength]
/-- Characterization of stopping words at level $l + 1$ starting with $k_l$. -/
theorem mem_stoppingWords_blowupScale_succ_head_iff [Fintype ι] [Nonempty ι] (k : ℕ → ι)
    (l : ℕ) (w : Dynamics.Word ι) :
    (w ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k (l + 1)) ∧ w.head? = some (k l)) ↔
      ∃ m ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k l), w = k l :: m := by
  have hu_succ := F.blowupScale_mem_Ioo_of_pos k (Nat.le_add_left 1 l)
  cases w with
  | nil => simp [Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one hu_succ]
  | cons a m =>
    simp only [List.head?_cons, Option.some.injEq, List.cons.injEq]
    refine ⟨fun ⟨hw, ha⟩ ↦ ?_, fun ⟨m', hm', ha, hm⟩ ↦ ?_⟩
    · subst ha; refine ⟨m, ?_, rfl, rfl⟩
      obtain ⟨_, hle, hgt⟩ :=
        (Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one hu_succ _).mp hw
      cases l with
      | zero =>
        simp only [blowupScale_zero, Dynamics.stoppingWords_one, Finset.mem_singleton]
        cases m with
        | nil => rfl
        | cons b v =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b v), Dynamics.wordProd_cons,
            blowupScale_succ, blowupScale_zero, one_mul] at hgt
          have hle1 : Dynamics.wordProd F.ratio (b :: v).dropLast ≤ 1 := by
            simpa using Dynamics.wordProd_take_le (fun i ↦ (F.ratio_pos i).le)
              (fun i ↦ (F.ratio_lt_one i).le) (b :: v).dropLast 0
          linarith [mul_le_of_le_one_right (F.ratio_pos (k 0)).le hle1]
      | succ l' =>
        have hu_l := F.blowupScale_mem_Ioo_of_pos k (Nat.le_add_left 1 l')
        have hm_ne : m ≠ [] := by
          rintro rfl; rw [Dynamics.wordProd_singleton, blowupScale_succ] at hle
          linarith [mul_lt_of_lt_one_left (F.ratio_pos (k (l' + 1))) hu_l.2]
        rw [Dynamics.wordProd_cons, blowupScale_succ, mul_comm (F.blowupScale k (l' + 1))] at hle
        rw [List.dropLast_cons_of_ne_nil hm_ne, Dynamics.wordProd_cons, blowupScale_succ,
          mul_comm (F.blowupScale k (l' + 1))] at hgt
        exact (Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one hu_l m).mpr ⟨hm_ne,
          le_of_mul_le_mul_left hle (F.ratio_pos _), lt_of_mul_lt_mul_left hgt (F.ratio_pos _).le⟩
    · subst ha; subst hm; refine ⟨?_, rfl⟩
      rw [Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one hu_succ]
      cases l with
      | zero =>
        simp only [blowupScale_zero, Dynamics.stoppingWords_one, Finset.mem_singleton] at hm'
        subst hm'; simp [blowupScale_succ, F.ratio_lt_one (k 0)]
      | succ l' =>
        obtain ⟨hm_ne, hm_le, hm_gt⟩ := (Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one
          (F.blowupScale_mem_Ioo_of_pos k (Nat.le_add_left 1 l')) m).mp hm'
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · rw [Dynamics.wordProd_cons, blowupScale_succ, mul_comm (F.blowupScale k (l' + 1))]
          exact mul_le_mul_of_nonneg_left hm_le (F.ratio_pos _).le
        · rw [List.dropLast_cons_of_ne_nil hm_ne, Dynamics.wordProd_cons, blowupScale_succ,
            mul_comm (F.blowupScale k (l' + 1))]
          exact mul_lt_mul_of_pos_left hm_gt (F.ratio_pos _)
lemma cons_mem_stoppingWords_blowupScale_succ [Fintype ι] [Nonempty ι] (k : ℕ → ι) (l : ℕ)
    {m : Dynamics.Word ι} (hm : m ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k l)) :
    k l :: m ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k (l + 1)) :=
  ((F.mem_stoppingWords_blowupScale_succ_head_iff k l (k l :: m)).mpr ⟨m, hm, rfl⟩).1
theorem monotone_stoppingCollection [Fintype ι] [Nonempty ι] (S : Set Euc[n]) (k : ℕ → ι) :
    Monotone (F.stoppingCollection S k) :=
  monotone_nat_of_le_succ fun l _ ⟨m, hm, hG⟩ ↦ ⟨k l :: m,
    F.cons_mem_stoppingWords_blowupScale_succ k l hm,
    by dsimp only at hG ⊢; rw [blowupCellMap_succ_cons, hG]⟩
theorem stoppingCollectionTotal_eq_iUnion_nat [Fintype ι] [Nonempty ι] (S : Set Euc[n])
    (k : ℕ → ι) : F.stoppingCollectionTotal S k = ⋃ l : ℕ, F.stoppingCollection S k l := by
  refine Subset.antisymm (iUnion_subset fun l ↦ subset_iUnion (F.stoppingCollection S k) (l + 1))
    (iUnion_subset fun l ↦ ?_)
  cases l with
  | zero =>
    exact (F.monotone_stoppingCollection S k (Nat.zero_le 1)).trans
      (subset_iUnion (fun m : ℕ ↦ F.stoppingCollection S k (m + 1)) 0)
  | succ m => exact subset_iUnion (fun m : ℕ ↦ F.stoppingCollection S k (m + 1)) m
theorem biUnion_stoppingWords_attractor [Fintype ι] [Nonempty ι] {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (⋃ m ∈ Dynamics.stoppingWords F.ratio u, Dynamics.wordMap F.branch m '' F.attractor) =
      F.attractor := by
  refine Subset.antisymm
    (iUnion₂_subset fun m _ ↦ F.isInvariantSet_attractor.wordMap_image_subset m) fun x hx ↦ ?_
  rw [attractor_def, ← range_ifsCodingMap F.isHyperbolicIFS_branch] at hx; rcases hx with ⟨ω, rfl⟩
  obtain ⟨m, ⟨hm_mem, hm_pref⟩, _⟩ :=
    Dynamics.existsUnique_stoppingWords_prefix F.ratio_pos F.ratio_lt_one hu ω
  refine mem_iUnion₂.mpr ⟨m, hm_mem, ?_⟩
  have hsplit : ω = Dynamics.seqAppendWord m (Dynamics.seqShift^[m.length] ω) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift ω m.length]
    rw [hm_pref]
  rw [hsplit, ifsCodingMap_seqAppendWord]
  exact ⟨ifsCodingMap F.isHyperbolicIFS_branch _,
    ifsCodingMap_mem_attractor F.isHyperbolicIFS_branch _, rfl⟩
theorem sUnion_stoppingCollection_attractor [Fintype ι] [Nonempty ι] (k : ℕ → ι) (l : ℕ) :
    ⋃₀ F.stoppingCollection F.attractor k l = F.blowupLevel k l := by
  rw [stoppingCollection, sUnion_image, blowupLevel_def]
  have hcut := F.biUnion_stoppingWords_attractor (F.blowupScale_mem_Ioc k l)
  simp only [Finset.mem_coe]; simp_rw [blowupCellMap_def, image_comp, ← image_iUnion₂, hcut]
theorem sUnion_stoppingCollectionTotal_attractor [Fintype ι] [Nonempty ι] (k : ℕ → ι) :
    ⋃₀ F.stoppingCollectionTotal F.attractor k = F.fractalBlowup k := by
  rw [stoppingCollectionTotal, sUnion_iUnion, fractalBlowup_def]
  exact iUnion_congr fun l ↦ F.sUnion_stoppingCollection_attractor k (l + 1)
theorem scale_bounds_of_mem_stoppingCollection_attractor [Fintype ι] [Nonempty ι]
    (k : ℕ → ι) (l : ℕ) {G : Set Euc[n]} (hG : G ∈ F.stoppingCollection F.attractor k l) :
    ∃ lam : ℝ, F.minRatio < lam ∧ lam ≤ 1 ∧ AreSimilarSetsWith lam F.attractor G := by
  rcases hG with ⟨m, hm, rfl⟩; have hu := F.blowupScale_mem_Ioc k l
  obtain ⟨hgt, hle⟩ := Dynamics.wordProd_stoppingWords_bounds F.ratio_pos F.ratio_lt_one hu hm
  exact ⟨Dynamics.wordProd F.ratio m / F.blowupScale k l, (lt_div_iff₀ hu.1).mpr hgt,
    (div_le_one hu.1).mpr hle, F.blowupCellMap k l m,
    F.isEuclideanSimilarityWith_invWordMap_comp_wordMap _ m, rfl⟩
/-- Sharpness witness for the upper scaling bound $1 > r_{\max}$ in $\Pi_A(\mathbf{k}|1)$. -/
theorem exists_stoppingCollection_scale_eq_one_gt_maxRatio [Fintype ι] [Nonempty ι] (k : ℕ → ι) :
    ∃ m ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k 1),
      Dynamics.wordProd F.ratio m / F.blowupScale k 1 = 1 ∧
        F.maxRatio < Dynamics.wordProd F.ratio m / F.blowupScale k 1 ∧
        F.blowupCellMap k 1 m '' F.attractor = F.attractor := by
  have hm : [k 0] ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k 1) := by
    simpa using F.cons_mem_stoppingWords_blowupScale_succ k 0
      (by simp : ([] : Dynamics.Word ι) ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k 0))
  have hdiv : Dynamics.wordProd F.ratio [k 0] / F.blowupScale k 1 = 1 := by
    rw [blowupScale_succ, blowupScale_zero, one_mul, Dynamics.wordProd_singleton,
      div_self (F.ratio_pos (k 0)).ne']
  exact ⟨[k 0], hm, hdiv, hdiv.symm ▸ F.maxRatio_lt_one, by simp [blowupCellMap_zero_nil]⟩
end SimilitudeIFS
end StoppingCollections
section StrichartzBlowupTheorem
namespace SimilitudeIFS
variable {ι : Type*} {n : ℕ} (F : SimilitudeIFS ι n)
/-- Newly introduced stopping words at blowup level $l \in \mathbb{N}$. -/
noncomputable def newStoppingWords [Fintype ι] (k : ℕ → ι) : ℕ → Finset (Dynamics.Word ι)
  | 0 => {[]}
  | l + 1 => by
    classical
    exact (Dynamics.stoppingWords F.ratio (F.blowupScale k (l + 1))).filter
      (fun w ↦ w.head? ≠ some (k l))
@[simp] lemma newStoppingWords_zero [Fintype ι] (k : ℕ → ι) : F.newStoppingWords k 0 = {[]} := rfl
lemma mem_newStoppingWords_succ_iff [Fintype ι] (k : ℕ → ι) (l : ℕ) (w : Dynamics.Word ι) :
    w ∈ F.newStoppingWords k (l + 1) ↔
      w ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k (l + 1)) ∧ w.head? ≠ some (k l) := by
  classical simp [newStoppingWords]
lemma newStoppingWords_subset_stoppingWords [Fintype ι] (k : ℕ → ι) (l : ℕ) :
    F.newStoppingWords k l ⊆ Dynamics.stoppingWords F.ratio (F.blowupScale k l) := by
  cases l with
  | zero => simp
  | succ m => intro w hw; exact ((F.mem_newStoppingWords_succ_iff k m w).mp hw).1
/-- Canonical index type parametrizing the pieces of $\mathcal{A}(\mathbf{k})$. -/
def BlowupPieceIndex [Fintype ι] (k : ℕ → ι) : Type _ :=
  Σ l : ℕ, {w : Dynamics.Word ι // w ∈ F.newStoppingWords k l}
instance instCountableBlowupPieceIndex [Fintype ι] (k : ℕ → ι) :
    Countable (F.BlowupPieceIndex k) := by unfold BlowupPieceIndex; infer_instance
instance instNonemptyBlowupPieceIndex [Fintype ι] (k : ℕ → ι) :
    Nonempty (F.BlowupPieceIndex k) := ⟨⟨0, ⟨[], by simp⟩⟩⟩
/-- Scaling ratio $\lambda_\alpha \in (r_{\min}, 1]$ of piece $\alpha$. -/
noncomputable def blowupPieceRatio [Fintype ι] (k : ℕ → ι) (α : F.BlowupPieceIndex k) : ℝ :=
  Dynamics.wordProd F.ratio α.2.1 / F.blowupScale k α.1
/-- Similitude map $f_{-\mathbf{k}|l} \circ f_w$ generating piece $\alpha$. -/
noncomputable def blowupPieceMap [Fintype ι] (k : ℕ → ι) (α : F.BlowupPieceIndex k) :
    Euc[n] → Euc[n] := F.blowupCellMap k α.1 α.2.1
/-- Attractor piece $\mathcal{G}_\alpha = g_\alpha(A)$ in Strichartz's blowup decomposition. -/
noncomputable def blowupPiece [Fintype ι] [Nonempty ι] (k : ℕ → ι)
    (α : F.BlowupPieceIndex k) : Set Euc[n] := F.blowupPieceMap k α '' F.attractor
/-- Open shadow $g_\alpha(U)$ associated with piece $\alpha$ and an OSC open set $U$. -/
noncomputable def blowupOpenPiece [Fintype ι] (U : Set Euc[n]) (k : ℕ → ι)
    (α : F.BlowupPieceIndex k) : Set Euc[n] := F.blowupPieceMap k α '' U
lemma isEuclideanSimilarityWith_blowupPieceMap [Fintype ι] (k : ℕ → ι)
    (α : F.BlowupPieceIndex k) :
    IsEuclideanSimilarityWith (F.blowupPieceRatio k α) (F.blowupPieceMap k α) :=
  F.isEuclideanSimilarityWith_invWordMap_comp_wordMap (Dynamics.seqRestrict k α.1) α.2.1
theorem blowupPieceRatio_bounds [Fintype ι] [Nonempty ι] (k : ℕ → ι)
    (α : F.BlowupPieceIndex k) :
    F.minRatio < F.blowupPieceRatio k α ∧ F.blowupPieceRatio k α ≤ 1 := by
  have hw := F.newStoppingWords_subset_stoppingWords k α.1 α.2.2
  have hu := F.blowupScale_mem_Ioc k α.1
  obtain ⟨hgt, hle⟩ := Dynamics.wordProd_stoppingWords_bounds F.ratio_pos F.ratio_lt_one hu hw
  exact ⟨(lt_div_iff₀ hu.1).mpr hgt, (div_le_one hu.1).mpr hle⟩
theorem areSimilarSetsWith_blowupPiece [Fintype ι] [Nonempty ι] (k : ℕ → ι)
    (α : F.BlowupPieceIndex k) :
    AreSimilarSetsWith (F.blowupPieceRatio k α) F.attractor (F.blowupPiece k α) :=
  ⟨F.blowupPieceMap k α, F.isEuclideanSimilarityWith_blowupPieceMap k α, rfl⟩
theorem isClosed_blowupPiece [Fintype ι] [Nonempty ι] (k : ℕ → ι) (α : F.BlowupPieceIndex k) :
    IsClosed (F.blowupPiece k α) :=
  ((F.areSimilarSetsWith_blowupPiece k α).isCompact F.isCompact_attractor).isClosed

private def liftNewWord (k : ℕ → ι) (l : ℕ) : ℕ → Dynamics.Word ι → Dynamics.Word ι
  | 0, w => w
  | d + 1, w => k (l + d) :: liftNewWord k l d w
private lemma blowupCellMap_liftNewWord (k : ℕ → ι) (l d : ℕ) (w : Dynamics.Word ι) :
    F.blowupCellMap k (l + d) (liftNewWord k l d w) = F.blowupCellMap k l w := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, liftNewWord, F.blowupCellMap_succ_cons, ih]
private lemma liftNewWord_mem_stoppingWords [Fintype ι] [Nonempty ι] (k : ℕ → ι) (l d : ℕ)
    {w : Dynamics.Word ι} (hw : w ∈ F.newStoppingWords k l) :
    liftNewWord k l d w ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k (l + d)) := by
  induction d with
  | zero => exact F.newStoppingWords_subset_stoppingWords k l hw
  | succ d ih =>
    rw [Nat.add_succ, liftNewWord]; exact F.cons_mem_stoppingWords_blowupScale_succ k (l + d) ih
private lemma liftNewWord_succ_ne [Fintype ι] (k : ℕ → ι) {l d : ℕ} {w₁ w₂ : Dynamics.Word ι}
    (hw₁ : w₁ ∈ F.newStoppingWords k (l + d + 1)) : w₁ ≠ liftNewWord k l (d + 1) w₂ := fun heq ↦
  ((F.mem_newStoppingWords_succ_iff k (l + d) w₁).mp hw₁).2 (by rw [heq]; rfl)

private lemma liftNewWord_eq_iff [Fintype ι] (k : ℕ → ι) {l₁ d₁ l₂ d₂ : ℕ}
    {w₁ w₂ : Dynamics.Word ι} (hw₁ : w₁ ∈ F.newStoppingWords k l₁)
    (hw₂ : w₂ ∈ F.newStoppingWords k l₂) (hsum : l₁ + d₁ = l₂ + d₂)
    (heq : liftNewWord k l₁ d₁ w₁ = liftNewWord k l₂ d₂ w₂) : l₁ = l₂ ∧ w₁ = w₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
    cases d₂ with
    | zero => obtain rfl : l₁ = l₂ := by omega
              exact ⟨rfl, heq⟩
    | succ d₂' => obtain rfl : l₁ = l₂ + d₂' + 1 := by omega
                  exact (F.liftNewWord_succ_ne k hw₁ heq).elim
  | succ d₁' ih =>
    cases d₂ with
    | zero => obtain rfl : l₂ = l₁ + d₁' + 1 := by omega
              exact (F.liftNewWord_succ_ne k hw₂ heq.symm).elim
    | succ d₂' => simp only [liftNewWord] at heq; exact ih (by omega) (List.cons.inj heq).2

theorem image_newStoppingWords_le_eq_stoppingCollection [Fintype ι] [Nonempty ι]
    (S : Set Euc[n]) (k : ℕ → ι) (L : ℕ) :
    {G | ∃ (l : ℕ) (_ : l ≤ L) (w : Dynamics.Word ι) (_ : w ∈ F.newStoppingWords k l),
        F.blowupCellMap k l w '' S = G} = F.stoppingCollection S k L := by
  induction L with
  | zero => ext G; simp [blowupCellMap_zero_nil, eq_comm]
  | succ L ih =>
    ext G; simp only [Set.mem_ofPred_eq, stoppingCollection, mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl, w, hw, rfl⟩; have hadd : l + (L + 1 - l) = L + 1 := by omega
      have h := congr_arg (fun g ↦ g '' S) (F.blowupCellMap_liftNewWord k l (L + 1 - l) w)
      exact ⟨liftNewWord k l (L + 1 - l) w,
        by simpa only [hadd] using F.liftNewWord_mem_stoppingWords k l (L + 1 - l) hw,
        by simpa only [hadd] using h⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases hhead : m.head? = some (k L)
      · obtain ⟨m', hm', rfl⟩ :=
          (F.mem_stoppingWords_blowupScale_succ_head_iff k L m).mp ⟨hm, hhead⟩
        rw [F.blowupCellMap_succ_cons]
        have hmem : F.blowupCellMap k L m' '' S ∈ F.stoppingCollection S k L := ⟨m', hm', rfl⟩
        rw [← ih] at hmem; rcases hmem with ⟨l, hl, w, hw, heq⟩
        exact ⟨l, Nat.le_succ_of_le hl, w, hw, heq⟩
      · exact ⟨L + 1, le_rfl, m, (F.mem_newStoppingWords_succ_iff k L m).mpr ⟨hm, hhead⟩, rfl⟩

theorem range_blowupPiece_eq_stoppingCollectionTotal [Fintype ι] [Nonempty ι] (k : ℕ → ι) :
    range (F.blowupPiece k) = F.stoppingCollectionTotal F.attractor k := by
  rw [stoppingCollectionTotal_eq_iUnion_nat]; ext G; simp only [mem_range, mem_iUnion]
  refine ⟨fun ⟨⟨l, ⟨w, hw⟩⟩, hG⟩ ↦ ⟨l, ?_⟩, fun ⟨L, hG⟩ ↦ ?_⟩
  · rw [← F.image_newStoppingWords_le_eq_stoppingCollection]; exact ⟨l, le_rfl, w, hw, hG⟩
  · rw [← F.image_newStoppingWords_le_eq_stoppingCollection] at hG
    rcases hG with ⟨l, _, w, hw, rfl⟩; exact ⟨⟨l, ⟨w, hw⟩⟩, rfl⟩
theorem iUnion_blowupPiece_eq_fractalBlowup [Fintype ι] [Nonempty ι] (k : ℕ → ι) :
    (⋃ α : F.BlowupPieceIndex k, F.blowupPiece k α) = F.fractalBlowup k := by
  rw [← sUnion_range, range_blowupPiece_eq_stoppingCollectionTotal,
    sUnion_stoppingCollectionTotal_attractor]

/-- Under any OSC witness $U$, the open shadow pieces $\mathcal{U}_\alpha$ are pairwise disjoint. -/
theorem pairwise_disjoint_blowupOpenPiece [Fintype ι] [Nonempty ι] {U : Set Euc[n]}
    (hU_maps : ∀ i : ι, F.branch i '' U ⊆ U)
    (hU_disj : Pairwise (fun i j ↦ Disjoint (F.branch i '' U) (F.branch j '' U))) (k : ℕ → ι) :
    Pairwise (fun α β : F.BlowupPieceIndex k ↦
      Disjoint (F.blowupOpenPiece U k α) (F.blowupOpenPiece U k β)) := by
  rintro ⟨l₁, ⟨w₁, hw₁⟩⟩ ⟨l₂, ⟨w₂, hw₂⟩⟩ hne
  let L := max l₁ l₂
  have hsum₁ : l₁ + (L - l₁) = L := Nat.add_sub_of_le (le_max_left l₁ l₂)
  have hsum₂ : l₂ + (L - l₂) = L := Nat.add_sub_of_le (le_max_right l₁ l₂)
  let m₁ := liftNewWord k l₁ (L - l₁) w₁; let m₂ := liftNewWord k l₂ (L - l₂) w₂
  have hm₁ : m₁ ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k L) := by
    simpa only [hsum₁] using F.liftNewWord_mem_stoppingWords k l₁ (L - l₁) hw₁
  have hm₂ : m₂ ∈ Dynamics.stoppingWords F.ratio (F.blowupScale k L) := by
    simpa only [hsum₂] using F.liftNewWord_mem_stoppingWords k l₂ (L - l₂) hw₂
  have hm_ne : m₁ ≠ m₂ := fun hm_eq ↦ by
    obtain ⟨hl_eq, hw_eq⟩ := F.liftNewWord_eq_iff k hw₁ hw₂ (hsum₁.trans hsum₂.symm) hm_eq
    subst hl_eq; subst hw_eq; exact hne rfl
  have huL := F.blowupScale_mem_Ioc k L
  have hdisj_word := disjoint_wordMap_image_of_not_prefix hU_maps hU_disj
    (fun i ↦ (F.bijective_branch i).1)
    (fun hp ↦ hm_ne (Dynamics.stoppingWords_prefixFree F.ratio_pos F.ratio_lt_one huL hm₁ hm₂ hp))
    (fun hp ↦
      hm_ne (Dynamics.stoppingWords_prefixFree F.ratio_pos F.ratio_lt_one huL hm₂ hm₁ hp).symm)
  have heq₁ : F.blowupOpenPiece U k ⟨l₁, ⟨w₁, hw₁⟩⟩ = F.blowupCellMap k L m₁ '' U := by
    simpa only [blowupOpenPiece, blowupPieceMap, hsum₁] using
      congr_arg (fun g ↦ g '' U) (F.blowupCellMap_liftNewWord k l₁ (L - l₁) w₁).symm
  have heq₂ : F.blowupOpenPiece U k ⟨l₂, ⟨w₂, hw₂⟩⟩ = F.blowupCellMap k L m₂ '' U := by
    simpa only [blowupOpenPiece, blowupPieceMap, hsum₂] using
      congr_arg (fun g ↦ g '' U) (F.blowupCellMap_liftNewWord k l₂ (L - l₂) w₂).symm
  rw [heq₁, heq₂, blowupCellMap_def, blowupCellMap_def, image_comp, image_comp]
  exact disjoint_image_of_injective (bijective_invWordMap F.bijective_branch _).1 hdisj_word

/-- Canonical-index Strichartz blowup theorem under `SatisfiesUnboundedOSC`. -/
theorem exists_blowupPiece_inter_ball_bound [Fintype ι] [Nonempty ι]
    (hosc : SatisfiesUnboundedOSC F.branch) (k : ℕ → ι) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (c : Euc[n]) {R : ℝ}, 0 ≤ R →
        {α : F.BlowupPieceIndex k | (F.blowupPiece k α ∩ Metric.closedBall c R).Nonempty}.Finite ∧
        ({α : F.BlowupPieceIndex k |
          (F.blowupPiece k α ∩ Metric.closedBall c R).Nonempty}.ncard : ℝ) ≤ C * (R + 1) ^ n) ∧
      (∀ (c : Euc[n]) {R : ℝ}, 1 ≤ R →
        {α : F.BlowupPieceIndex k | (F.blowupPiece k α ∩ Metric.ball c R).Nonempty}.Finite ∧
        ({α : F.BlowupPieceIndex k |
          (F.blowupPiece k α ∩ Metric.ball c R).Nonempty}.ncard : ℝ) ≤ C * R ^ n) ∧
      LocallyFinite (F.blowupPiece k) ∧ IsClosed (F.fractalBlowup k) := by
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_maps, hU_disj, hA_sub⟩ :=
    exists_bounded_open_attractor_subset_closure_of_satisfiesUnboundedOSC
      F.isHyperbolicIFS_branch F.isOpenMap_branch hosc
  let D : ℝ := Metric.diam U
  have hden_pos : 0 < F.minRatio ^ n * volume.real U := mul_pos (pow_pos F.minRatio_pos n)
    (ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_bdd.measure_lt_top.ne)
  let K₀ : ℝ := volume.real (Metric.closedBall (0 : Euc[n]) 1) / (F.minRatio ^ n * volume.real U)
  have hK₀_nn : 0 ≤ K₀ := div_nonneg measureReal_nonneg hden_pos.le
  let C₀ : ℝ := max 1 (K₀ * (max 1 D) ^ n)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := C₀ * (2 : ℝ) ^ n
  have hpair := F.pairwise_disjoint_blowupOpenPiece hU_maps hU_disj k
  let hitsClosed (c : Euc[n]) (R : ℝ) :=
    {α : F.BlowupPieceIndex k | (F.blowupPiece k α ∩ Metric.closedBall c R).Nonempty}
  let hitsOpen (c : Euc[n]) (R : ℝ) :=
    {α : F.BlowupPieceIndex k | (F.blowupPiece k α ∩ Metric.ball c R).Nonempty}
  have hclosed_bound : ∀ (c : Euc[n]) {R : ℝ}, 0 ≤ R →
      (hitsClosed c R).Finite ∧ ((hitsClosed c R).ncard : ℝ) ≤ C₀ * (R + 1) ^ n := by
    intro c R hR; have hRD_nn : 0 ≤ R + D := add_nonneg hR Metric.diam_nonneg
    have hcard_S : ∀ S : Finset (F.BlowupPieceIndex k), (↑S : Set _) ⊆ hitsClosed c R →
        (S.card : ℝ) ≤ C₀ * (R + 1) ^ n := by
      intro S hS
      have hsub_ball : ∀ α ∈ S, F.blowupOpenPiece U k α ⊆ Metric.closedBall c (R + D) := by
        rintro α hα _ ⟨u, hu, rfl⟩; obtain ⟨_, ⟨a₀, ha₀, rfl⟩, hz_ball⟩ := hS hα
        have hdist_yz : dist (F.blowupPieceMap k α u) (F.blowupPieceMap k α a₀) ≤ D :=
          calc dist (F.blowupPieceMap k α u) (F.blowupPieceMap k α a₀)
              = F.blowupPieceRatio k α * dist u a₀ :=
                (F.isEuclideanSimilarityWith_blowupPieceMap k α).dist_eq u a₀
            _ ≤ 1 * Metric.diam (closure U) := mul_le_mul (F.blowupPieceRatio_bounds k α).2
                  (Metric.dist_le_diam_of_mem hU_bdd.closure (subset_closure hu) (hA_sub ha₀))
                  dist_nonneg zero_le_one
            _ = D := by rw [one_mul, Metric.diam_closure]
        rw [Metric.mem_closedBall] at hz_ball ⊢
        exact (dist_triangle _ (F.blowupPieceMap k α a₀) _).trans (by linarith)
      have hmeas : ∀ α ∈ S, MeasurableSet (F.blowupOpenPiece U k α) := fun α _ ↦
        ((F.isEuclideanSimilarityWith_blowupPieceMap k α).isOpenMap U hU_open).measurableSet
      have hsum_vol : ∑ α ∈ S, volume (F.blowupOpenPiece U k α) ≤
          ENNReal.ofReal ((R + D) ^ n) * volume (Metric.closedBall (0 : Euc[n]) 1) :=
        calc ∑ α ∈ S, volume (F.blowupOpenPiece U k α)
            = volume (⋃ α ∈ S, F.blowupOpenPiece U k α) :=
              (measure_biUnion_finset (hpair.set_pairwise ↑S) hmeas).symm
          _ ≤ volume (Metric.closedBall c (R + D)) := measure_mono (iUnion₂_subset hsub_ball)
          _ = ENNReal.ofReal ((R + D) ^ n) * volume (Metric.closedBall (0 : Euc[n]) 1) := by
              rw [Measure.addHaar_closedBall' volume c hRD_nn, finrank_euclideanSpace_fin]
      have hlow_vol : S.card • (ENNReal.ofReal (F.minRatio ^ n) * volume U) ≤
          ∑ α ∈ S, volume (F.blowupOpenPiece U k α) := by
        rw [← Finset.sum_const]; refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [blowupOpenPiece, (F.isEuclideanSimilarityWith_blowupPieceMap k α).volume_image U]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ F.minRatio_pos.le (F.blowupPieceRatio_bounds k α).1.le n)) zero_le
      have hrhs_ne_top :
          ENNReal.ofReal ((R + D) ^ n) * volume (Metric.closedBall (0 : Euc[n]) 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top Metric.isBounded_closedBall.measure_lt_top.ne
      have htoReal := ENNReal.toReal_mono hrhs_ne_top (hlow_vol.trans hsum_vol)
      simp only [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg F.minRatio_pos.le n),
        ENNReal.toReal_ofReal (pow_nonneg hRD_nn n), ← measureReal_def] at htoReal
      have hSK : (S.card : ℝ) ≤ K₀ * (R + D) ^ n := by
        dsimp only [K₀]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
      have hRD_le : (R + D) ^ n ≤ (max 1 D) ^ n * (R + 1) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hRD_nn (by nlinarith [le_max_left 1 D, le_max_right 1 D]) n
      calc (S.card : ℝ) ≤ K₀ * ((max 1 D) ^ n * (R + 1) ^ n) :=
            hSK.trans (mul_le_mul_of_nonneg_left hRD_le hK₀_nn)
        _ = (K₀ * (max 1 D) ^ n) * (R + 1) ^ n := by ring
        _ ≤ C₀ * (R + 1) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) n)
    have hP_fin : (hitsClosed c R).Finite := by
      by_contra hinf; let B : ℕ := ⌊C₀ * (R + 1) ^ n⌋₊ + 1
      obtain ⟨S, hSP, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf B
      have hle := hcard_S S hSP; rw [hScard] at hle
      have hgt : C₀ * (R + 1) ^ n < (B : ℝ) := by
        dsimp only [B]; push_cast; exact Nat.lt_floor_add_one _
      linarith
    exact ⟨hP_fin, (Set.ncard_eq_toFinset_card _ hP_fin).symm ▸ hcard_S hP_fin.toFinset (by simp)⟩
  have hlarge_R : ∀ (c : Euc[n]) {R : ℝ}, 1 ≤ R →
      (hitsOpen c R).Finite ∧ ((hitsOpen c R).ncard : ℝ) ≤ C * R ^ n := by
    intro c R hR; obtain ⟨hfin, hnc⟩ := hclosed_bound c (zero_le_one.trans hR)
    have hsub : hitsOpen c R ⊆ hitsClosed c R :=
      fun _ hα ↦ hα.mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)
    refine ⟨hfin.subset hsub, ?_⟩
    have hR2 : (R + 1) ^ n ≤ (2 : ℝ) ^ n * R ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) n
    calc ((hitsOpen c R).ncard : ℝ) ≤ ((hitsClosed c R).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub hfin
      _ ≤ C₀ * ((2 : ℝ) ^ n * R ^ n) := hnc.trans (mul_le_mul_of_nonneg_left hR2 hC₀_pos.le)
      _ = C * R ^ n := by ring
  have hloc : LocallyFinite (F.blowupPiece k) := fun x ↦
    ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, (hlarge_R x le_rfl).1⟩
  refine ⟨C, mul_pos hC₀_pos (by positivity), fun c R hR ↦ ?_, hlarge_R, hloc,
    F.iUnion_blowupPiece_eq_fractalBlowup k ▸ hloc.isClosed_iUnion (F.isClosed_blowupPiece k)⟩
  obtain ⟨hfin, hnc⟩ := hclosed_bound c hR
  exact ⟨hfin, hnc.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC₀_pos.le (one_le_pow₀ (by norm_num))) (pow_nonneg (by linarith) n))⟩

private theorem nonempty_newStoppingWords_succ_of_nontrivial [Fintype ι] [Nontrivial ι]
    (k : ℕ → ι) (l : ℕ) : (F.newStoppingWords k (l + 1)).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne (k l); let ω : ℕ → ι := fun _ ↦ j
  have hu := F.blowupScale_mem_Ioo_of_pos k (Nat.le_add_left 1 l)
  obtain ⟨w, ⟨hw_mem, hw_pref⟩, _⟩ :=
    Dynamics.existsUnique_stoppingWords_prefix F.ratio_pos F.ratio_lt_one ⟨hu.1, hu.2.le⟩ ω
  obtain ⟨hw_ne, _, _⟩ :=
    (Dynamics.mem_stoppingWords_iff F.ratio_pos F.ratio_lt_one hu w).mp hw_mem
  refine ⟨w, (F.mem_newStoppingWords_succ_iff k l w).mpr ⟨hw_mem, ?_⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hw_ne).ne'
  have hhead : (Dynamics.seqRestrict ω w.length).head? = w.head? := congr_arg List.head? hw_pref
  rw [← hhead, hm, Dynamics.seqRestrict_succ, List.head?_cons, ne_eq, Option.some.injEq]; exact hj

theorem nonempty_equiv_nat_blowupPieceIndex [Fintype ι] [Nontrivial ι] (k : ℕ → ι) :
    Nonempty (ℕ ≃ F.BlowupPieceIndex k) := by
  choose w hw using fun l ↦ F.nonempty_newStoppingWords_succ_of_nontrivial k l
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (F.BlowupPieceIndex k)
  exact Function.Embedding.antisymm
    ⟨fun l ↦ ⟨l + 1, ⟨w l, hw l⟩⟩, fun _ _ h ↦ Nat.succ.inj (congr_arg Sigma.fst h)⟩ ⟨g, hg⟩

/-- Strichartz's fractal blowup theorem ($\mathbb{N}$-indexed sequence formulation). -/
theorem strichartz_blowup_theorem [Fintype ι] [Nontrivial ι]
    (hosc : SatisfiesUnboundedOSC F.branch) (k : ℕ → ι) :
    ∃ (𝒢 : ℕ → Set Euc[n]) (lam : ℕ → ℝ) (C : ℝ),
      0 < C ∧ F.fractalBlowup k = (⋃ j : ℕ, 𝒢 j) ∧
      (∀ j : ℕ, F.minRatio < lam j ∧ lam j ≤ 1 ∧ AreSimilarSetsWith (lam j) F.attractor (𝒢 j)) ∧
      (∀ (c : Euc[n]) {R : ℝ}, 1 ≤ R →
        {j : ℕ | (𝒢 j ∩ Metric.ball c R).Nonempty}.Finite ∧
        ({j : ℕ | (𝒢 j ∩ Metric.ball c R).Nonempty}.ncard : ℝ) ≤ C * R ^ n) ∧
      LocallyFinite 𝒢 ∧
      (∀ {K : Set Euc[n]}, IsCompact K →
        ∃ N : ℕ, ∀ M ≥ N, F.fractalBlowup k ∩ K = (⋃ j < M, 𝒢 j) ∩ K) := by
  obtain ⟨e⟩ := F.nonempty_equiv_nat_blowupPieceIndex k
  obtain ⟨C, hC_pos, hall_R, hlarge_R, hloc, _⟩ := F.exists_blowupPiece_inter_ball_bound hosc k
  let 𝒢 : ℕ → Set Euc[n] := fun j ↦ F.blowupPiece k (e j)
  let lam : ℕ → ℝ := fun j ↦ F.blowupPieceRatio k (e j)
  have h_union : F.fractalBlowup k = ⋃ j : ℕ, 𝒢 j := by
    rw [← F.iUnion_blowupPiece_eq_fractalBlowup k]; ext x; simp [𝒢, e.surjective.exists]
  refine ⟨𝒢, lam, C, hC_pos, h_union, fun j ↦ ⟨(F.blowupPieceRatio_bounds k (e j)).1,
    (F.blowupPieceRatio_bounds k (e j)).2, F.areSimilarSetsWith_blowupPiece k (e j)⟩, ?_,
    hloc.comp_injective e.injective, ?_⟩
  · intro c R hR; obtain ⟨hfin, hncard⟩ := hlarge_R c hR
    have himg : e '' {j : ℕ | (𝒢 j ∩ Metric.ball c R).Nonempty} =
        {α : F.BlowupPieceIndex k | (F.blowupPiece k α ∩ Metric.ball c R).Nonempty} := by
      ext α; simp only [mem_image, Set.mem_ofPred_eq, 𝒢]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj,
        fun hα ↦ ⟨e.symm α, by simpa using hα, e.apply_symm_apply α⟩⟩
    refine ⟨Finite.of_finite_image (himg ▸ hfin) e.injective.injOn, ?_⟩
    rwa [← Set.ncard_image_of_injective _ e.injective, himg]
  · intro K hK; obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Euc[n])
    obtain ⟨hfin_R, _⟩ := hall_R 0 (le_max_left 0 R₀)
    have hsub_K : e '' {j : ℕ | (𝒢 j ∩ K).Nonempty} ⊆
        {α | (F.blowupPiece k α ∩ Metric.closedBall 0 (max 0 R₀)).Nonempty} := fun _ ⟨j, hj, hje⟩ ↦
      hje ▸ hj.mono (inter_subset_inter_right _
        (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R₀))))
    have hfin_K := Finite.of_finite_image (hfin_R.subset hsub_K) e.injective.injOn
    refine ⟨hfin_K.toFinset.sup id + 1, fun M hMN ↦ Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx_blow, hxK⟩; rw [h_union, mem_iUnion] at hx_blow; rcases hx_blow with ⟨j, hxj⟩
      exact ⟨mem_iUnion₂.mpr ⟨j, Nat.lt_of_le_of_lt
        (Finset.le_sup (f := id) (hfin_K.mem_toFinset.mpr ⟨x, hxj, hxK⟩))
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hMN), hxj⟩, hxK⟩
    · rw [h_union]; exact inter_subset_inter_left K (iUnion₂_subset fun j _ ↦ subset_iUnion 𝒢 j)
end SimilitudeIFS

/-- Small-radius counterexample on $\mathbb{R}^{n+1}$: no constant $C$ bounds the ball-intersection
count by $C \cdot R^{n+1}$ for all $R > 0$. -/
theorem not_exists_piece_count_le_mul_pow_all_pos {I : Type*} [Nonempty I] (n : ℕ)
    (𝒢 : I → Set Euc[n + 1]) (hne : ∀ j : I, (𝒢 j).Nonempty) :
    ¬ ∃ C : ℝ, ∀ (c : Euc[n + 1]) {R : ℝ}, 0 < R →
        {j : I | (𝒢 j ∩ Metric.ball c R).Nonempty}.Finite ∧
        ({j : I | (𝒢 j ∩ Metric.ball c R).Nonempty}.ncard : ℝ) ≤ C * R ^ (n + 1) := by
  rintro ⟨C, hC⟩; obtain ⟨j₀⟩ := ‹Nonempty I›; obtain ⟨c, hc⟩ := hne j₀
  let R : ℝ := (max 1 (2 * |C|))⁻¹
  have hmax_pos : 0 < max 1 (2 * |C|) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_pos : 0 < R := inv_pos.mpr hmax_pos
  have hR_le_one : R ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  obtain ⟨hfin, hle⟩ := hC c hR_pos
  have hcard_pos : 1 ≤ ({j : I | (𝒢 j ∩ Metric.ball c R).Nonempty}.ncard : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt
      ((Set.ncard_pos hfin).mpr ⟨j₀, c, hc, Metric.mem_ball_self hR_pos⟩)
  have hCR_lt : C * R ^ (n + 1) < 1 :=
    calc C * R ^ (n + 1)
        ≤ |C| * R ^ (n + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hR_pos.le _)
      _ ≤ |C| * R ^ 1 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hR_pos.le hR_le_one (Nat.le_add_left 1 n)) (abs_nonneg C)
      _ = |C| / max 1 (2 * |C|) := by rw [pow_one, div_eq_mul_inv]
      _ ≤ (max 1 (2 * |C|) / 2) / max 1 (2 * |C|) :=
          div_le_div_of_nonneg_right (by linarith [le_max_right 1 (2 * |C|)]) hmax_pos.le
      _ = 1 / 2 := by rw [div_right_comm, div_self hmax_pos.ne']
      _ < 1 := by norm_num
  linarith

/-- Concrete OSC instantiation of `not_exists_piece_count_le_mul_pow_all_pos` on
`dyadicCubeSimilitudeIFS (n + 1)`. -/
theorem not_exists_dyadicCube_blowupPiece_le_mul_pow_all_pos (n : ℕ)
    (k : ℕ → (Fin (n + 1) → Fin 2)) :
    SatisfiesUnboundedOSC (dyadicCubeSimilitudeIFS (n + 1)).branch ∧
    ¬ ∃ C : ℝ, ∀ (c : Euc[n + 1]) {R : ℝ}, 0 < R →
        {α : (dyadicCubeSimilitudeIFS (n + 1)).BlowupPieceIndex k |
          ((dyadicCubeSimilitudeIFS (n + 1)).blowupPiece k α ∩
            Metric.ball c R).Nonempty}.Finite ∧
        ({α : (dyadicCubeSimilitudeIFS (n + 1)).BlowupPieceIndex k |
          ((dyadicCubeSimilitudeIFS (n + 1)).blowupPiece k α ∩
            Metric.ball c R).Nonempty}.ncard : ℝ) ≤ C * R ^ (n + 1) :=
  ⟨satisfiesUnboundedOSC_of_satisfiesOSC (satisfiesOSC_dyadicCubeSimilitudeIFS (n + 1)),
    not_exists_piece_count_le_mul_pow_all_pos n _ fun α ↦
      ((dyadicCubeSimilitudeIFS (n + 1)).areSimilarSetsWith_blowupPiece k α).nonempty_iff.mp
        (dyadicCubeSimilitudeIFS (n + 1)).nonempty_attractor⟩
end StrichartzBlowupTheorem

/-! ### 6. Combining Reverse IFS and Fractal Blowups for Homothety Systems -/

section HomothetyBlowupAndRIFS
variable {ι : Type*} {n : ℕ}

/-- Auxiliary affine expansion map $t_j(x) = r^{-1}(x + b_j - b_{i_0})$. -/
noncomputable def homothetyRIFSMap (r : ℝ) (b : ι → Euc[n]) (i₀ j : ι) (x : Euc[n]) : Euc[n] :=
  r⁻¹ • (x + b j - b i₀)
@[simp, grind =] lemma homothetyRIFSMap_apply (r : ℝ) (b : ι → Euc[n]) (i₀ j : ι) (x : Euc[n]) :
    homothetyRIFSMap r b i₀ j x = r⁻¹ • (x + b j - b i₀) := rfl
@[simp] theorem isFixedPt_homothetyRIFSMap_zero (r : ℝ) (b : ι → Euc[n]) (i₀ : ι) :
    Function.IsFixedPt (homothetyRIFSMap r b i₀ i₀) 0 := by simp [Function.IsFixedPt]
theorem dist_homothetyRIFSMap (r : ℝ) (b : ι → Euc[n]) (i₀ j : ι) (x y : Euc[n]) :
    dist (homothetyRIFSMap r b i₀ j x) (homothetyRIFSMap r b i₀ j y) = |r|⁻¹ * dist x y := by
  rw [homothetyRIFSMap_apply, homothetyRIFSMap_apply, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_inv, show x + b j - b i₀ - (y + b j - b i₀) = x - y by abel,
    ← dist_eq_norm]
theorem isExpansiveWith_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) (i₀ j : ι) : IsExpansiveWith r⁻¹ (homothetyRIFSMap r b i₀ j) :=
  ⟨(one_lt_inv₀ hr0).mpr hr1, fun x y _ ↦ by rw [dist_homothetyRIFSMap, abs_of_pos hr0]⟩
theorem fixedPoints_homothetyRIFSMap_self {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) (i₀ : ι) : Function.fixedPoints (homothetyRIFSMap r b i₀ i₀) = {0} :=
  Subset.antisymm (fun _ hx ↦ mem_singleton_iff.mpr <|
    (isExpansiveWith_homothetyRIFSMap hr0 hr1 b i₀ i₀).isExpansive.subsingleton_fixedPoints hx
      (isFixedPt_homothetyRIFSMap_zero r b i₀))
    (singleton_subset_iff.mpr (isFixedPt_homothetyRIFSMap_zero r b i₀))
theorem isReverseIFS_homothetyRIFSMap {m : ℕ} (hm : 1 < m) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : Fin m → Euc[n]) (i₀ : Fin m) : IsReverseIFS (homothetyRIFSMap r b i₀) :=
  ⟨hm, fun j ↦ (isExpansiveWith_homothetyRIFSMap hr0 hr1 b i₀ j).isExpansive⟩
theorem isInvariantSet_forwardOrbit_homothetyRIFSMap (r : ℝ) (b : ι → Euc[n]) (i₀ : ι) :
    (0 : Euc[n]) ∈ forwardOrbit (homothetyRIFSMap r b i₀) 0 ∧
      IsInvariantSet (homothetyRIFSMap r b i₀) (forwardOrbit (homothetyRIFSMap r b i₀) 0) :=
  isInvariantSet_forwardOrbit_of_mem_periodicPointSet
    ⟨[i₀], List.cons_ne_nil i₀ [], by simp [Function.IsFixedPt]⟩

/-- Core algebraic intertwining identity $f_{i_0}^{-1}(f_j(a) + d) = a + t_j(d)$. -/
theorem invBranch_homothety_branch_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) (i₀ j : ι) (a d : Euc[n]) :
    invBranch (homothetySimilitudeIFS hr0 hr1 b).bijective_branch i₀
        ((homothetySimilitudeIFS hr0 hr1 b).branch j a + d) =
      a + homothetyRIFSMap r b i₀ j d := by
  let F := homothetySimilitudeIFS hr0 hr1 b
  apply (F.bijective_branch i₀).1; rw [F_invBranch_apply F.bijective_branch]
  simp only [F, homothetySimilitudeIFS_branch_apply, homothetyRIFSMap_apply, smul_add, smul_sub,
    smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
theorem iterate_invBranch_homothety_wordMap_reverse_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) (i₀ : ι) (w : Dynamics.Word ι) (a d : Euc[n]) :
    (invBranch (homothetySimilitudeIFS hr0 hr1 b).bijective_branch i₀)^[w.length]
        (Dynamics.wordMap (homothetySimilitudeIFS hr0 hr1 b).branch w.reverse a + d) =
      a + Dynamics.wordMap (homothetyRIFSMap r b i₀) w d := by
  induction w generalizing a with
  | nil => simp
  | cons j u ih =>
    rw [List.length_cons, Function.iterate_succ_apply', List.reverse_cons,
      Dynamics.wordMap_append, Function.comp_apply, Dynamics.wordMap_singleton, ih,
      invBranch_homothety_branch_add, Dynamics.wordMap_cons, Function.comp_apply]

private lemma seqRestrict_const (i₀ : ι) (l : ℕ) :
    Dynamics.seqRestrict (fun _ : ℕ ↦ i₀) l = List.replicate l i₀ := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Dynamics.seqRestrict_succ, Dynamics.seqShift_def, ih]; rfl
private lemma invWordMap_replicate {X : Type*} {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i₀ : ι) (l : ℕ) :
    invWordMap hinv (List.replicate l i₀) = (invBranch hinv i₀)^[l] := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ, invWordMap_cons, ih, Function.iterate_succ']

theorem blowupLevel_const_eq_iterate_invBranch [Finite ι] [Nonempty ι] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (b : ι → Euc[n]) (i₀ : ι) (l : ℕ) :
    (homothetySimilitudeIFS hr0 hr1 b).blowupLevel (fun _ ↦ i₀) l =
      (invBranch (homothetySimilitudeIFS hr0 hr1 b).bijective_branch i₀)^[l] ''
        (homothetySimilitudeIFS hr0 hr1 b).attractor := by
  rw [SimilitudeIFS.blowupLevel_def, seqRestrict_const, invWordMap_replicate]
theorem fractalBlowup_const_eq_iUnion_iterate_invBranch [Finite ι] [Nonempty ι] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (b : ι → Euc[n]) (i₀ : ι) :
    (homothetySimilitudeIFS hr0 hr1 b).fractalBlowup (fun _ ↦ i₀) =
      ⋃ l : ℕ, (invBranch (homothetySimilitudeIFS hr0 hr1 b).bijective_branch i₀)^[l + 1] ''
        (homothetySimilitudeIFS hr0 hr1 b).attractor := by
  rw [SimilitudeIFS.fractalBlowup_def]
  exact iUnion_congr fun l ↦ blowupLevel_const_eq_iterate_invBranch hr0 hr1 b i₀ (l + 1)
theorem image_iterate_invBranch_wordMap_reverse {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (b : ι → Euc[n]) (i₀ : ι) (w : Dynamics.Word ι) (S : Set Euc[n]) :
    (invBranch (homothetySimilitudeIFS hr0 hr1 b).bijective_branch i₀)^[w.length] ''
        (Dynamics.wordMap (homothetySimilitudeIFS hr0 hr1 b).branch w.reverse '' S) =
      S + {Dynamics.wordMap (homothetyRIFSMap r b i₀) w 0} := by
  ext y; simp only [mem_image, Set.mem_add, mem_singleton_iff, exists_eq_left]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simpa only [add_zero] using
      (iterate_invBranch_homothety_wordMap_reverse_add hr0 hr1 b i₀ w a 0).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by simpa only [add_zero] using
      iterate_invBranch_homothety_wordMap_reverse_add hr0 hr1 b i₀ w a 0⟩

theorem blowupLevel_const_eq_attractor_add [Finite ι] [Nonempty ι] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (b : ι → Euc[n]) (i₀ : ι) (l : ℕ) :
    (homothetySimilitudeIFS hr0 hr1 b).blowupLevel (fun _ ↦ i₀) l =
      (homothetySimilitudeIFS hr0 hr1 b).attractor +
        {d | ∃ w ∈ Dynamics.wordsOfLength ι l,
          Dynamics.wordMap (homothetyRIFSMap r b i₀) w 0 = d} := by
  let F := homothetySimilitudeIFS hr0 hr1 b; rw [blowupLevel_const_eq_iterate_invBranch]
  have hcell : F.attractor =
      ⋃ w ∈ Dynamics.wordsOfLength ι l, Dynamics.wordMap F.branch w.reverse '' F.attractor := by
    have h1 : F.attractor =
        ⋃ v ∈ Dynamics.wordsOfLength ι l, Dynamics.wordMap F.branch v '' F.attractor := by
      simpa only [Dynamics.ifsCell_def] using
        Dynamics.attractor_eq_iUnion_ifsCell F.iUnion_image_branch_attractor.symm l
    conv_lhs => rw [h1]
    ext x; simp only [mem_iUnion, Dynamics.mem_wordsOfLength_iff]
    exact ⟨fun ⟨v, hv, hx⟩ ↦ ⟨v.reverse, by simp [hv], by simpa using hx⟩,
      fun ⟨w, hw, hx⟩ ↦ ⟨w.reverse, by simp [hw], hx⟩⟩
  calc (invBranch F.bijective_branch i₀)^[l] '' F.attractor
      = ⋃ w ∈ Dynamics.wordsOfLength ι l, (invBranch F.bijective_branch i₀)^[w.length] ''
          (Dynamics.wordMap F.branch w.reverse '' F.attractor) := by
        conv_lhs => rw [hcell, image_iUnion₂]
        exact iUnion_congr fun w ↦ iUnion_congr fun hw ↦ by
          rw [Dynamics.mem_wordsOfLength_iff.mp hw]
    _ = ⋃ w ∈ Dynamics.wordsOfLength ι l,
          (F.attractor + {Dynamics.wordMap (homothetyRIFSMap r b i₀) w 0}) :=
        iUnion_congr fun w ↦ iUnion_congr fun _ ↦
          image_iterate_invBranch_wordMap_reverse hr0 hr1 b i₀ w F.attractor
    _ = F.attractor + {d | ∃ w ∈ Dynamics.wordsOfLength ι l,
          Dynamics.wordMap (homothetyRIFSMap r b i₀) w 0 = d} := by
        ext y; simp only [mem_iUnion, Set.mem_add, mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨w, hw, a, ha, _, rfl, hy⟩ ↦ ⟨a, ha, _, ⟨w, hw, rfl⟩, hy⟩,
          fun ⟨a, ha, _, ⟨w, hw, rfl⟩, hy⟩ ↦ ⟨w, hw, a, ha, _, rfl, hy⟩⟩

/-- Strichartz's Minkowski-sum theorem combining reverse IFS and fractal blowups:
$\mathcal{A}(\overline{i_0}) = A + D$ for $D = \mathrm{forwardOrbit}\,t\,0$. -/
theorem fractalBlowup_const_eq_attractor_add_forwardOrbit [Finite ι] [Nonempty ι] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (b : ι → Euc[n]) (i₀ : ι) :
    let F := homothetySimilitudeIFS hr0 hr1 b
    let t := homothetyRIFSMap r b i₀
    let D := forwardOrbit t 0
    Function.IsFixedPt (t i₀) 0 ∧ IsInvariantSet t D ∧
      F.fractalBlowup (fun _ ↦ i₀) = F.attractor + D := by
  refine ⟨isFixedPt_homothetyRIFSMap_zero r b i₀,
    (isInvariantSet_forwardOrbit_homothetyRIFSMap r b i₀).2, ?_⟩
  change (homothetySimilitudeIFS hr0 hr1 b).fractalBlowup (fun _ ↦ i₀) = _
  rw [SimilitudeIFS.fractalBlowup_def]; simp_rw [blowupLevel_const_eq_attractor_add hr0 hr1 b i₀]
  ext y; simp only [mem_iUnion, Set.mem_add, Set.mem_ofPred_eq, Dynamics.mem_wordsOfLength_iff,
    mem_forwardOrbit_iff]
  refine ⟨fun ⟨m, a, ha, _, ⟨w, hw, rfl⟩, hy⟩ ↦
    ⟨a, ha, _, ⟨w, fun hnil ↦ by simp [hnil] at hw, rfl⟩, hy⟩, ?_⟩
  rintro ⟨a, ha, _, ⟨w, hw_ne, rfl⟩, hy⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hw_ne).ne'
  exact ⟨m, a, ha, _, ⟨w, hm, rfl⟩, hy⟩

/-- Restriction of $t_j(x) = r^{-1}(x + b_j - b_{i_0})$ to $D = \mathrm{forwardOrbit}\,t\,0$. -/
noncomputable def homothetyRIFSRestrict (r : ℝ) (b : ι → Euc[n]) (i₀ j : ι)
    (x : forwardOrbit (homothetyRIFSMap r b i₀) 0) :
    forwardOrbit (homothetyRIFSMap r b i₀) 0 :=
  ⟨homothetyRIFSMap r b i₀ j x.1, F_mem_forwardOrbit_of_mem x.2 j⟩
@[simp, grind =] lemma coe_homothetyRIFSRestrict (r : ℝ) (b : ι → Euc[n]) (i₀ j : ι)
    (x : forwardOrbit (homothetyRIFSMap r b i₀) 0) :
    (homothetyRIFSRestrict r b i₀ j x : Euc[n]) = homothetyRIFSMap r b i₀ j x.1 := rfl
theorem isReverseIFS_homothetyRIFSRestrict {m : ℕ} (hm : 1 < m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (b : Fin m → Euc[n]) (i₀ : Fin m) :
    IsReverseIFS (homothetyRIFSRestrict r b i₀) := by
  refine ⟨hm, fun j ↦ ⟨r⁻¹, (one_lt_inv₀ hr0).mpr hr1, fun x y _ ↦ ?_⟩⟩
  change r⁻¹ * dist x.1 y.1 ≤ dist (homothetyRIFSMap r b i₀ j x.1) (homothetyRIFSMap r b i₀ j y.1)
  rw [dist_homothetyRIFSMap, abs_of_pos hr0]

private lemma wordMap_homothetyRIFSMap_replicate_zero (r : ℝ) (b : ι → Euc[n]) (i₀ : ι) (k : ℕ) :
    Dynamics.wordMap (homothetyRIFSMap r b i₀) (List.replicate k i₀) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Dynamics.wordMap_cons, Function.comp_apply, ih,
      isFixedPt_homothetyRIFSMap_zero]

/-- Under `SatisfiesUnboundedOSC`, $D = \mathrm{forwardOrbit}\,t\,0$ is uniformly discrete. -/
theorem exists_uniform_discrete_forwardOrbit_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {b : ι → Euc[n]}
    (hosc : SatisfiesUnboundedOSC (homothetySimilitudeIFS hr0 hr1 b).branch) (i₀ : ι) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ forwardOrbit (homothetyRIFSMap r b i₀) 0,
      ∀ y ∈ forwardOrbit (homothetyRIFSMap r b i₀) 0, x ≠ y → δ ≤ dist x y := by
  let F := homothetySimilitudeIFS hr0 hr1 b; let t := homothetyRIFSMap r b i₀
  rcases hosc with ⟨O, hO_open, ⟨x₀, hx₀⟩, hO_maps, hO_disj⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀
  have hm_mem : ∀ u v : Euc[n], dist v u < 2 * ε → x₀ + (2 : ℝ)⁻¹ • (u + v) ∈ O + {u} :=
    fun u v huv ↦ ⟨x₀ + (2 : ℝ)⁻¹ • (v - u), hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm]; linarith,
      u, rfl, by simp only [smul_add, smul_sub]; module⟩
  refine ⟨2 * ε, by positivity, ?_⟩
  rintro d₁ ⟨w₁, _, rfl⟩ d₂ ⟨w₂, _, rfl⟩ hd_ne
  let L : ℕ := max w₁.length w₂.length
  let u₁ := w₁ ++ List.replicate (L - w₁.length) i₀
  let u₂ := w₂ ++ List.replicate (L - w₂.length) i₀
  have hu₁_len : u₁.length = L := by
    simp only [u₁, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (le_max_left _ _)
  have hu₂_len : u₂.length = L := by
    simp only [u₂, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (le_max_right _ _)
  have hu₁_val : Dynamics.wordMap t u₁ 0 = Dynamics.wordMap t w₁ 0 := by
    simp [u₁, wordMap_homothetyRIFSMap_replicate_zero, t]
  have hu₂_val : Dynamics.wordMap t u₂ 0 = Dynamics.wordMap t w₂ 0 := by
    simp [u₂, wordMap_homothetyRIFSMap_replicate_zero, t]
  have hlen_rev : u₁.reverse.length = u₂.reverse.length := by simp [hu₁_len, hu₂_len]
  have hdisj_word := disjoint_wordMap_image_of_length_eq hO_maps hO_disj
    (fun i ↦ (F.bijective_branch i).1) hlen_rev
    (fun hrev ↦ hd_ne (by rw [← hu₁_val, ← hu₂_val, List.reverse_inj.mp hrev]))
  have hdisj_trans : Disjoint
      (O + {Dynamics.wordMap t w₁ 0}) (O + {Dynamics.wordMap t w₂ 0}) := by
    rw [← hu₁_val, ← hu₂_val, ← image_iterate_invBranch_wordMap_reverse hr0 hr1 b i₀ u₁ O,
      ← image_iterate_invBranch_wordMap_reverse hr0 hr1 b i₀ u₂ O, hu₁_len, hu₂_len]
    exact disjoint_image_of_injective
      ((bijective_invBranch F.bijective_branch i₀).1.iterate L) hdisj_word
  by_contra! hlt
  set d₁' := Dynamics.wordMap t w₁ 0; set d₂' := Dynamics.wordMap t w₂ 0
  have hm₁ := hm_mem d₁' d₂' (dist_comm d₁' d₂' ▸ hlt)
  have hm₂ := hm_mem d₂' d₁' hlt
  rw [add_comm d₂' d₁'] at hm₂
  exact Set.disjoint_left.mp hdisj_trans hm₁ hm₂

theorem isClosed_forwardOrbit_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b : ι → Euc[n]}
    (hosc : SatisfiesUnboundedOSC (homothetySimilitudeIFS hr0 hr1 b).branch) (i₀ : ι) :
    IsClosed (forwardOrbit (homothetyRIFSMap r b i₀) 0) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_uniform_discrete_forwardOrbit_homothetyRIFSMap hr0 hr1 hosc i₀
  rw [← isSeqClosed_iff_isClosed]; intro u x hu hux
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hux (δ / 2) (half_pos hδ)
  have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
    by_contra hne
    have hlt : dist (u k) (u N) < δ := (dist_triangle (u k) x (u N)).trans_lt
      (by linarith [hN k hk, dist_comm x (u N) ▸ hN N le_rfl])
    exact hlt.not_ge (hsep (u k) (hu k) (u N) (hu N) hne)
  have hx_eq : x = u N := tendsto_nhds_unique hux
    (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk ↦ (hconst k hk).symm))
  rw [hx_eq]; exact hu N
theorem discreteTopology_forwardOrbit_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b : ι → Euc[n]}
    (hosc : SatisfiesUnboundedOSC (homothetySimilitudeIFS hr0 hr1 b).branch) (i₀ : ι) :
    DiscreteTopology (forwardOrbit (homothetyRIFSMap r b i₀) 0) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_uniform_discrete_forwardOrbit_homothetyRIFSMap hr0 hr1 hosc i₀
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨x, hx⟩
  have hball_eq : ({⟨x, hx⟩} : Set (forwardOrbit (homothetyRIFSMap r b i₀) 0)) =
      Metric.ball ⟨x, hx⟩ δ := by
    ext ⟨y, hy⟩; simp only [mem_singleton_iff, Subtype.mk.injEq, Metric.mem_ball, Subtype.dist_eq]
    refine ⟨fun h ↦ by subst h; simpa using hδ, fun hlt ↦ ?_⟩
    by_contra hne; exact hlt.not_ge (hsep y hy x hx hne)
  rw [hball_eq]; exact Metric.isOpen_ball
theorem properSpace_forwardOrbit_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b : ι → Euc[n]}
    (hosc : SatisfiesUnboundedOSC (homothetySimilitudeIFS hr0 hr1 b).branch) (i₀ : ι) :
    ProperSpace (forwardOrbit (homothetyRIFSMap r b i₀) 0) :=
  ProperSpace.of_isClosed (isClosed_forwardOrbit_homothetyRIFSMap hr0 hr1 hosc i₀)
theorem locallyCompactSpace_forwardOrbit_homothetyRIFSMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b : ι → Euc[n]}
    (hosc : SatisfiesUnboundedOSC (homothetySimilitudeIFS hr0 hr1 b).branch) (i₀ : ι) :
    LocallyCompactSpace (forwardOrbit (homothetyRIFSMap r b i₀) 0) := by
  let _ := properSpace_forwardOrbit_homothetyRIFSMap hr0 hr1 hosc i₀
  infer_instance
end HomothetyBlowupAndRIFS
end Papers.arxiv_2302_10372
