module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Yatharth Dubey,
   "Branch-and-Bound versus Lift-and-Project Relaxations in Combinatorial Optimization",
   arXiv:2311.00185, https://arxiv.org/abs/2311.00185, DOI:
   https://doi.org/10.1007/s10107-025-02248-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00185.BranchAndBound

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lift-and-Project Operators, Sequential Convexification, and the Sherali–Adams Hierarchy

Formalizes Section 2.2 ("Lift-and-Project") and the Sherali–Adams half of Section 1 Example 1 from
Gérard Cornuéjols and Yatharth Dubey, *"Branch-and-Bound versus Lift-and-Project Relaxations in
Combinatorial Optimization"* (`arXiv:2311.00185`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2311_00185.liftAndProject`, `Papers.arxiv_2311_00185.iteratedLiftAndProject`:
  operators $L(P)$ and $L^k(P)$, commutation `iteratedLiftAndProject_inter_coord_eq`, expansion
  `iteratedLiftAndProject_succ_eq_iInter`, and `iteratedLiftAndProject_card_eq_integerHull`.
- `Papers.arxiv_2311_00185.height_lemma`: Dash–Günlük–Molinaro height lemma producing a point
  strictly above a hyperplane inside the intersection of cones over an affine basis of the
  hyperplane with a bounded nonempty set strictly separated from it.
- `Papers.arxiv_2311_00185.zeroSlice`, `Papers.arxiv_2311_00185.claim_smaller_J`,
  `Papers.arxiv_2311_00185.exists_lt_on_iteratedLiftAndProject`,
  `Papers.arxiv_2311_00185.iteratedLiftAndProject_ne_integerHull`: zero-fixed slices $P^J$,
  downward slice-dimension and facet propagation, and canonical lift-and-project rank lower bound.
- `Papers.arxiv_2311_00185.seqConvexHull`, `Papers.arxiv_2311_00185.bccOp`: sequential
  convexification $P_S$ and $B^k(P)$, `bccOp_one_eq_liftAndProject`, `bccOp_card_eq_integerHull`,
  and `iteratedLiftAndProject_subset_bccOp`.
- `Papers.arxiv_2311_00185.sheraliAdams`,
  `Papers.arxiv_2311_00185.sheraliAdams_exists_extendedFormulation`,
  `Papers.arxiv_2311_00185.graphStableSetMatrix`,
  `Papers.arxiv_2311_00185.indicator_div_mem_sheraliAdams_graphStableSetMatrix`,
  `Papers.arxiv_2311_00185.completeGraph_sheraliAdams_ne_integerHull`: level-$k$ Sherali–Adams
  operator $SA^k(P)$ on `cubePolytope A b`, chain `sheraliAdams_relaxation_chain`, exactness
  `sheraliAdams_card_eq_integerHull`, truncated-moment extended formulation, general-graph Laurent
  pseudo-moment witness, and complete-graph stable-set lower bound ($|V| \ge 3$, with sharpness at
  $|V| \le 2$ via `edgeStableSetPolytope_top_eq_integerHull_of_card_le_two`).

## Source correspondence
- `main.tex`, Section 1 Example 1 (`lines 148–154`, Sherali–Adams
  half) and Section 2.2 (, ,
  , , ,
  `lines 201–290`).

## Formalization Notes
- In Section 2.2 (`lines 241–245`),  ranges over $t \in [n - 1]$ and
  writes $\{x \in P^J : c x \ge \delta\}$ in item 2. At $t = 1$ ($n \ge 2$), $\dim((P^J)_I) = 1$
  forces $P^J = (P^J)_I \subseteq P_I$, contradicting item 3
  (`lp_lower_bound_contradiction_at_t_eq_one`), so the rank theorem requires $2 \le t < |n|$; in
  item 2, the superlevel set can equal $(P^J)_I$ (`not_isFacet_superlevel_unitCube_fin2`), and the
  intended facet is $\{x \in (P^J)_I \mid c \cdot x = \delta\}$ (as `line 257` confirms).
- In Section 1 (`lines 148–154`), Example 1 requires $n = |V| \ge 3$ for $\sum_{v \in V} x_v \le 1$
  to fail on $SA^{n-3}(P)$; for $|V| \le 2$, $P = P_I$ already holds
  (`edgeStableSetPolytope_top_eq_integerHull_of_card_le_two`).
-/

@[expose] public section
namespace Papers.arxiv_2311_00185

open scoped Matrix

/-! ### Canonical Lift-and-Project Operator $L(P)$ and $L^k(P)$ -/
/-- The canonical single-round lift-and-project operator $L(P) = \bigcap_{i} \mathrm{conv}((P \cap
\{x \mid x_i = 0\}) \cup (P \cap \{x \mid x_i = 1\}))$. -/
def liftAndProject {n : Type*} (P : Set (n → ℝ)) : Set (n → ℝ) := ⋂ i : n, convexHull ℝ ((P ∩ {x |
  x i = 0}) ∪ (P ∩ {x | x i = 1}))
lemma liftAndProject_def {n : Type*} (P : Set (n → ℝ)) : liftAndProject P = ⋂ i : n, convexHull ℝ
  ((P ∩ {x | x i = 0}) ∪ (P ∩ {x | x i = 1})) := rfl
@[simp, grind =] lemma mem_liftAndProject_iff {n : Type*} {P : Set (n → ℝ)} {x : n → ℝ} : x ∈
  liftAndProject P ↔ ∀ i : n, x ∈ convexHull ℝ ((P ∩ {x | x i = 0}) ∪ (P ∩ {x | x i = 1})) :=
  Set.mem_iInter
/-- `liftAndProject P` is always convex. -/
theorem convex_liftAndProject {n : Type*} (P : Set (n → ℝ)) : Convex ℝ (liftAndProject P) :=
  convex_iInter fun _ ↦ convex_convexHull ℝ _
/-- `liftAndProject` is monotone with respect to set inclusion. -/
theorem liftAndProject_mono {n : Type*} {P Q : Set (n → ℝ)} (h : P ⊆ Q) : liftAndProject P ⊆
  liftAndProject Q := Set.iInter_mono fun _ ↦ convexHull_mono <| Set.union_subset_union
  (Set.inter_subset_inter_left _ h) (Set.inter_subset_inter_left _ h)
/-- On a nonempty coordinate type `n`, `liftAndProject P ⊆ P` whenever `P` is convex. -/
theorem liftAndProject_subset_of_convex {n : Type*} [Nonempty n] {P : Set (n → ℝ)} (hP : Convex ℝ
  P) : liftAndProject P ⊆ P := (Set.iInter_subset _ ‹Nonempty n›.some).trans (convexHull_min
  (Set.union_subset Set.inter_subset_left Set.inter_subset_left) hP)
/-- On a nonempty coordinate type `n`, `liftAndProject P ⊆ convexHull ℝ P`. -/
theorem liftAndProject_subset_convexHull {n : Type*} [Nonempty n] (P : Set (n → ℝ)) :
  liftAndProject P ⊆ convexHull ℝ P := (liftAndProject_mono (subset_convexHull ℝ P)).trans
  (liftAndProject_subset_of_convex (convex_convexHull ℝ P))
private lemma zero_or_one_of_mem_piBox_intPoints {n : Type*} {x : n → ℝ}
    (hbox : x ∈ Convex.piBox (0 : n → ℝ) 1) (hint : x ∈ intPoints n) (i : n) : x i = 0 ∨ x i = 1 :=
  (unitCube_inter_intPoints_eq_zeroOnePoints n ▸ ⟨hbox, hint⟩ : x ∈ zeroOnePoints n) i
private lemma mem_intPoints_of_forall_zero_or_one {n : Type*} {x : n → ℝ}
    (hx : ∀ i : n, x i = 0 ∨ x i = 1) : x ∈ intPoints n := zeroOnePoints_subset_intPoints n hx
/-- Every integer hull of `P ⊆ [0, 1]^n` is contained in `liftAndProject P`. -/
theorem integerHull_subset_liftAndProject {n : Type*} {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox 0 1)
  : integerHull P ⊆ liftAndProject P := convexHull_min (fun _ ⟨hxP, hxInt⟩ ↦
  mem_liftAndProject_iff.mpr fun i ↦ subset_convexHull ℝ _ <| (zero_or_one_of_mem_piBox_intPoints
  (hP hxP) hxInt i).imp (⟨hxP, ·⟩) (⟨hxP, ·⟩)) (convex_liftAndProject P)
/-- The $k$-round iterated canonical lift-and-project operator $L^k(P)$. -/
def iteratedLiftAndProject {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  liftAndProject^[k] P
lemma iteratedLiftAndProject_def {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : iteratedLiftAndProject k P
  = liftAndProject^[k] P := rfl
@[simp] lemma iteratedLiftAndProject_zero {n : Type*} (P : Set (n → ℝ)) : iteratedLiftAndProject 0
  P = P := rfl
@[simp] lemma iteratedLiftAndProject_one {n : Type*} (P : Set (n → ℝ)) : iteratedLiftAndProject 1 P
  = liftAndProject P := rfl
@[simp] lemma iteratedLiftAndProject_succ {n : Type*} (k : ℕ) (P : Set (n → ℝ)) :
  iteratedLiftAndProject (k + 1) P = liftAndProject (iteratedLiftAndProject k P) :=
  Function.iterate_succ_apply' liftAndProject k P
/-- Alternate step equation $L^{k+1}(P) = L^k(L(P))$. -/
lemma iteratedLiftAndProject_succ' {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : iteratedLiftAndProject
  (k + 1) P = iteratedLiftAndProject k (liftAndProject P) := Function.iterate_succ_apply
  liftAndProject k P
/-- `iteratedLiftAndProject k P` is convex whenever `1 ≤ k` or `P` is convex. -/
theorem convex_iteratedLiftAndProject {n : Type*} {k : ℕ} {P : Set (n → ℝ)} (h : 1 ≤ k ∨ Convex ℝ
  P) : Convex ℝ (iteratedLiftAndProject k P) := by
  cases k with
  | zero => exact h.resolve_left (by omega)
  | succ k => rw [iteratedLiftAndProject_succ]; exact convex_liftAndProject _
/-- `iteratedLiftAndProject k` is monotone with respect to set inclusion. -/
theorem iteratedLiftAndProject_mono {n : Type*} (k : ℕ) {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
  iteratedLiftAndProject k P ⊆ iteratedLiftAndProject k Q := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [iteratedLiftAndProject_succ] using liftAndProject_mono ih
private lemma convex_piBox_zero_one (n : Type*) : Convex ℝ (Convex.piBox (0 : n → ℝ) 1) := by
  rw [Convex.piBox_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_Icc 0 1
/-- On a nonempty coordinate type `n`, `iteratedLiftAndProject k P ⊆ P` for convex `P`. -/
theorem iteratedLiftAndProject_subset_of_convex {n : Type*} [Nonempty n] (k : ℕ) {P : Set (n → ℝ)}
  (hP : Convex ℝ P) : iteratedLiftAndProject k P ⊆ P := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [iteratedLiftAndProject_succ]
    exact (liftAndProject_mono ih).trans (liftAndProject_subset_of_convex hP)
/-- On a nonempty coordinate type `n`, `L^{k'}(P) ⊆ L^k(P)` whenever `k ≤ k'` and `P` is convex. -/
theorem iteratedLiftAndProject_antitone_level {n : Type*} [Nonempty n] {P : Set (n → ℝ)} (hP :
  Convex ℝ P) {k k' : ℕ} (hle : k ≤ k') : iteratedLiftAndProject k' P ⊆ iteratedLiftAndProject k P
  := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, iteratedLiftAndProject_succ]
    exact (liftAndProject_subset_of_convex (convex_iteratedLiftAndProject (Or.inr hP))).trans ih
/-- For any `P ⊆ [0, 1]^n`, `iteratedLiftAndProject k P ⊆ [0, 1]^n` for all `k : ℕ`. -/
theorem iteratedLiftAndProject_subset_piBox {n : Type*} (k : ℕ) {P : Set (n → ℝ)} (hP : P ⊆
  Convex.piBox 0 1) : iteratedLiftAndProject k P ⊆ Convex.piBox 0 1 := by
  by_cases hn : Nonempty n
  · exact (iteratedLiftAndProject_mono k hP).trans (iteratedLiftAndProject_subset_of_convex k
      (convex_piBox_zero_one n))
  · rw [not_nonempty_iff] at hn; exact fun _ _ i ↦ hn.elim i
/-- Every integer hull of `P ⊆ [0, 1]^n` is contained in `iteratedLiftAndProject k P` whenever `1 ≤
k` or `P` is convex. -/
theorem integerHull_subset_iteratedLiftAndProject {n : Type*} {k : ℕ} {P : Set (n → ℝ)} (hP : P ⊆
  Convex.piBox 0 1) (hk : 1 ≤ k ∨ Convex ℝ P) : integerHull P ⊆ iteratedLiftAndProject k P := by
  induction k with
  | zero => exact integerHull_subset_of_convex (hk.resolve_left (by omega))
  | succ k ih =>
    rw [iteratedLiftAndProject_succ]; cases k with
    | zero => exact integerHull_subset_liftAndProject hP
    | succ m =>
      have hsub := ih (Or.inl (Nat.succ_pos m)); have hIm : integerHull P ⊆ integerHull
        (iteratedLiftAndProject (m + 1) P) := convexHull_mono fun x hx ↦ ⟨hsub (subset_convexHull ℝ
        _ hx), hx.2⟩
      exact hIm.trans (integerHull_subset_liftAndProject
        (iteratedLiftAndProject_subset_piBox (m + 1) hP))
private lemma convex_coord_hyperplane {n : Type*} (j : n) (a : ℝ) : Convex ℝ {x : n → ℝ | x j = a}
  := fun _ hx _ hy _ _ _ _ huv ↦ by
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, ← add_mul, huv, one_mul]
private lemma convexHull_inter_coord_eq {n : Type*} {S : Set (n → ℝ)} (hS : S ⊆ Convex.piBox 0 1)
    (j : n) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    convexHull ℝ S ∩ {x | x j = a} = convexHull ℝ (S ∩ {x | x j = a}) := by
  rcases ha with rfl | rfl
  · simpa using (BBTree.branch j .leaf .leaf).atom_convexHull_eq hS [false]
  · simpa using (BBTree.branch j .leaf .leaf).atom_convexHull_eq hS [true]
/-- Single-round commutation of `liftAndProject` with fixing `x j = a` (`a ∈ {0, 1}`). -/
theorem liftAndProject_inter_coord_eq {n : Type*} {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox 0 1) (j
  : n) {a : ℝ} (ha : a = 0 ∨ a = 1) : liftAndProject P ∩ {x | x j = a} = liftAndProject (P ∩ {x | x
  j = a}) := by
  have : Nonempty n := ⟨j⟩; rw [liftAndProject_def, liftAndProject_def, Set.iInter_inter]
  refine Set.iInter_congr fun i ↦ ?_
  rw [convexHull_inter_coord_eq (Set.union_subset (Set.inter_subset_left.trans hP)
    (Set.inter_subset_left.trans hP)) j ha]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto
/-- **Coordinate-fixing commutation for iterated lift-and-project**: for `P ⊆ [0, 1]^n` and `a ∈
{0, 1}`, $L^k(P) \cap \{x \mid x_j = a\} = L^k(P \cap \{x \mid x_j = a\})$. -/
theorem iteratedLiftAndProject_inter_coord_eq {n : Type*} {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox
  0 1) (j : n) (k : ℕ) {a : ℝ} (ha : a = 0 ∨ a = 1) : iteratedLiftAndProject k P ∩ {x | x j = a} =
  iteratedLiftAndProject k (P ∩ {x | x j = a}) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLiftAndProject_succ, liftAndProject_inter_coord_eq
    (iteratedLiftAndProject_subset_piBox k hP) j ha, ih, ← iteratedLiftAndProject_succ]
/-- Recursive disjunctive expansion of `iteratedLiftAndProject (k + 1) P` for `P ⊆ [0, 1]^n`. -/
theorem iteratedLiftAndProject_succ_eq_iInter {n : Type*} {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox
  0 1) (k : ℕ) : iteratedLiftAndProject (k + 1) P = ⋂ i : n, convexHull ℝ (iteratedLiftAndProject k
  (P ∩ {x | x i = 0}) ∪ iteratedLiftAndProject k (P ∩ {x | x i = 1})) := by
  rw [iteratedLiftAndProject_succ, liftAndProject_def]
  exact Set.iInter_congr fun i ↦ by rw [iteratedLiftAndProject_inter_coord_eq hP i k (Or.inl rfl),
    iteratedLiftAndProject_inter_coord_eq hP i k (Or.inr rfl)]

/-! ### Dash–Günlük–Molinaro Height Lemma -/
/-- **Dash–Günlük–Molinaro height lemma**: given `a ≠ 0` in `ι → ℝ`, `Fintype.card ι` affinely
independent points `s : ι → (ι → ℝ)` on `{x | a ⬝ᵥ x = b}`, `b < b'`, and bounded nonempty `R ⊆ {x
| b' ≤ a ⬝ᵥ x}`, there exists `x ∈ ⋂ r ∈ R, convexHull ℝ (Set.range s ∪ {r})` with `b < a ⬝ᵥ x`. -/
theorem height_lemma {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : a ≠ 0) {b b' : ℝ} {s : ι → (ι → ℝ)}
  (hs_aff : AffineIndependent ℝ s) (hs_eq : ∀ i : ι, a ⬝ᵥ s i = b) (hbb' : b < b') {R : Set (ι →
  ℝ)} (hR_bdd : Bornology.IsBounded R) (hR_ne : R.Nonempty) (hR_ge : ∀ r ∈ R, b' ≤ a ⬝ᵥ r) : ∃ x ∈
  ⋂ r ∈ R, convexHull ℝ (Set.range s ∪ {r}), b < a ⬝ᵥ x := by
  classical
  have hne_ι : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; exact ha (funext fun i ↦ h.elim i)
  obtain ⟨r₀, hr₀R⟩ := hR_ne; have hgap : 0 < b' - b := sub_pos.mpr hbb'; let d₀ : ℝ := a ⬝ᵥ r₀ - b
  have hd₀_ge : b' - b ≤ d₀ := by dsimp [d₀]; linarith [hR_ge r₀ hr₀R]
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hgap hd₀_ge
  let u : ι → (ι → ℝ) := fun i ↦ s i - r₀
  have hu_dot (i : ι) : a ⬝ᵥ u i = -d₀ := by simp only [u, dotProduct_sub, hs_eq, d₀]; ring
  have hu_li : LinearIndependent ℝ u := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hdot : a ⬝ᵥ (∑ i : ι, c i • u i) = 0 := by rw [hc, dotProduct_zero]
    simp only [dotProduct_sum, dotProduct_smul, hu_dot, smul_eq_mul, ← Finset.sum_mul] at hdot
    have hsum_c := (mul_eq_zero.mp hdot).resolve_right (neg_ne_zero.mpr hd₀_pos.ne')
    have hw : Finset.univ.weightedVSub s c = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_c r₀,
        Finset.weightedVSubOfPoint_apply]; exact hc
    exact fun i ↦ hs_aff Finset.univ c hsum_c hw i (Finset.mem_univ i)
  let e : Module.Basis ι ℝ (ι → ℝ) := basisOfPiSpaceOfLinearIndependent hu_li
  have he_apply (i : ι) : e i = u i := by rw [coe_basisOfPiSpaceOfLinearIndependent]
  have hmem_conv_s (z : ι → ℝ) (hz : a ⬝ᵥ z = b) (hnn : ∀ i : ι, 0 ≤ e.coord i (z - r₀)) : z ∈
    convexHull ℝ (Set.range s) := by
    have hrepr : ∑ i : ι, e.coord i (z - r₀) • u i = z - r₀ := by
      simpa only [e.coord_apply, he_apply] using e.sum_repr (z - r₀)
    have hdot := congrArg (a ⬝ᵥ ·) hrepr
    simp only [dotProduct_sum, dotProduct_smul, hu_dot, smul_eq_mul, ← Finset.sum_mul,
      dotProduct_sub, hz, show b - a ⬝ᵥ r₀ = 1 * (-d₀) by dsimp [d₀]; ring] at hdot
    have hsum1 := mul_right_cancel₀ (neg_ne_zero.mpr hd₀_pos.ne') hdot
    have hexp : ∑ i : ι, e.coord i (z - r₀) • u i = (∑ i : ι, e.coord i (z - r₀) • s i) - (∑ i : ι,
      e.coord i (z - r₀)) • r₀ := by
      simp only [u, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hrepr, hsum1, one_smul] at hexp; rw [← sub_left_inj.mp hexp.symm]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) hsum1 fun i _ ↦ subset_convexHull ℝ _
      ⟨i, rfl⟩
  let N : ℝ := Fintype.card ι; have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let shat : ι → ℝ := N⁻¹ • ∑ j : ι, s j
  have hshat_eq : a ⬝ᵥ shat = b := by
    simp only [shat, dotProduct_smul, dotProduct_sum, hs_eq, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, nsmul_eq_mul]; exact inv_mul_cancel_left₀ hN_pos.ne' b
  have hcoord_shat (i : ι) : e.coord i (shat - r₀) = N⁻¹ := by
    have hshat_u : shat - r₀ = ∑ j : ι, N⁻¹ • e j := by
      ext k; simp only [he_apply, u, shat, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; rw [inv_mul_cancel_left₀ hN_pos.ne' (r₀ k)]
    rw [hshat_u, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, e.coord_apply, e.repr_self_apply]; simp
    · intro j _ hji; rw [map_smul, e.coord_apply, e.repr_self_apply]; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  obtain ⟨M, hM_pos, hM_R⟩ : ∃ M : ℝ, 0 < M ∧ ∀ r ∈ R, ‖r - shat‖ ≤ M := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := shat).mp hR_bdd
    exact ⟨max C 1, by positivity, fun r hr ↦ (dist_eq_norm r shat ▸
      Metric.mem_closedBall.mp (hC hr)).trans (le_max_left C 1)⟩
  let f : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦ (e.coord k).toContinuousLinearMap
  let Lmax : ℝ := 1 + ∑ k : ι, ‖f k‖
  have hLmax_pos : 0 < Lmax := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg (f k))
  have hcoord_lip (i : ι) (z : ι → ℝ) : |e.coord i (z - r₀) - N⁻¹| ≤ Lmax * ‖z - shat‖ := by
    rw [← hcoord_shat i, ← map_sub, show (z - r₀) - (shat - r₀) = z - shat by abel]
    refine (Real.norm_eq_abs _ ▸ (f i).le_opNorm (z - shat)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k)) (Finset.mem_univ i)]
  let K : ℝ := 2 * (‖r₀ - shat‖ + M) / (b' - b); have hK_pos : 0 < K := div_pos (by positivity) hgap
  let ε : ℝ := min ((b' - b) / 2) ((2 * N * Lmax * K)⁻¹)
  have hε_pos : 0 < ε := lt_min (half_pos hgap) (inv_pos.mpr (by positivity))
  let x : ι → ℝ := shat + (ε / d₀) • (r₀ - shat)
  have hx_dot : a ⬝ᵥ x = b + ε := by
    simp only [x, dotProduct_add, dotProduct_smul, dotProduct_sub, hshat_eq, smul_eq_mul]
    rw [show a ⬝ᵥ r₀ - b = d₀ from rfl, div_mul_cancel₀ ε hd₀_pos.ne']
  refine ⟨x, Set.mem_iInter₂.mpr fun r hr ↦ ?_, by linarith⟩
  let dr : ℝ := a ⬝ᵥ r - b; have hdr_ge : b' - b ≤ dr := by dsimp [dr]; linarith [hR_ge r hr]
  have hdr_pos : 0 < dr := lt_of_lt_of_le hgap hdr_ge; let lam : ℝ := ε / dr
  have hlam_pos : 0 < lam := div_pos hε_pos hdr_pos
  have hlam_le_half : lam ≤ 1 / 2 := by
    dsimp [lam]; rw [div_le_iff₀ hdr_pos]
    linarith [min_le_left ((b' - b) / 2) (2 * N * Lmax * K)⁻¹]
  have h1lam_pos : 0 < 1 - lam := by linarith
  let zr : ι → ℝ := (1 - lam)⁻¹ • (x - lam • r)
  have hzr_decomp : (1 - lam) • zr + lam • r = x := by
    simp [zr, smul_smul, mul_inv_cancel₀ h1lam_pos.ne']
  have hzr_dot : a ⬝ᵥ zr = b := by
    simp only [zr, dotProduct_smul, dotProduct_sub, hx_dot, smul_eq_mul]
    have hlam_dr : lam * a ⬝ᵥ r = lam * b + ε := by
      rw [show a ⬝ᵥ r = b + dr by dsimp [dr]; ring, mul_add]
      linarith [div_mul_cancel₀ ε hdr_pos.ne']
    rw [hlam_dr, show b + ε - (lam * b + ε) = (1 - lam) * b by ring,
      inv_mul_cancel_left₀ h1lam_pos.ne']
  have hzr_sub : zr - shat = (1 - lam)⁻¹ • ((ε / d₀) • (r₀ - shat) - lam • (r - shat)) := by
    rw [show zr - shat = (1 - lam)⁻¹ • (x - lam • r - (1 - lam) • shat) by
      rw [smul_sub, inv_smul_smul₀ h1lam_pos.ne']]
    congr 1; ext j; simp only [x, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hzr_norm : ‖zr - shat‖ ≤ ε * K := by
    rw [hzr_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1lam_pos.le)]
    have hinv_le : (1 - lam)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1lam_pos zero_lt_two]; linarith
    have htri : ‖(ε / d₀) • (r₀ - shat) - lam • (r - shat)‖ ≤
        (ε / (b' - b)) * (‖r₀ - shat‖ + M) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hε_pos.le hd₀_pos.le),
        Real.norm_of_nonneg hlam_pos.le]
      linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hε_pos.le hgap hd₀_ge)
        (norm_nonneg (r₀ - shat)), mul_le_mul (div_le_div_of_nonneg_left hε_pos.le hgap hdr_ge)
        (hM_R r hr) (norm_nonneg _) (div_nonneg hε_pos.le hgap.le)]
    exact (mul_le_mul hinv_le htri (norm_nonneg _) zero_le_two).trans_eq (by dsimp [K]; ring)
  have hzr_conv : zr ∈ convexHull ℝ (Set.range s) := hmem_conv_s zr hzr_dot fun i ↦ by
    have hLK : Lmax * K ≠ 0 := (mul_pos hLmax_pos hK_pos).ne'
    have hprod : Lmax * ‖zr - shat‖ ≤ (2 * N)⁻¹ := calc
      Lmax * ‖zr - shat‖ ≤ Lmax * (ε * K) := mul_le_mul_of_nonneg_left hzr_norm hLmax_pos.le
      _ = ε * (Lmax * K) := by ring
      _ ≤ (2 * N * Lmax * K)⁻¹ * (Lmax * K) := mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_pos hLmax_pos hK_pos).le
      _ = (2 * N)⁻¹ := by rw [show 2 * N * Lmax * K = (2 * N) * (Lmax * K) by ring, mul_inv,
          mul_assoc, inv_mul_cancel₀ hLK, mul_one]
    have hpos : 0 ≤ N⁻¹ - (2 * N)⁻¹ := by
      rw [show (2 * N)⁻¹ = N⁻¹ / 2 by rw [mul_comm, mul_inv]; ring]; linarith [inv_pos.mpr hN_pos]
    linarith [(abs_le.mp (hcoord_lip i zr)).1]
  rw [← hzr_decomp]; exact convex_convexHull ℝ (Set.range s ∪ {r})
    (convexHull_mono Set.subset_union_left hzr_conv)
    (subset_convexHull ℝ (Set.range s ∪ {r}) (Or.inr rfl)) h1lam_pos.le hlam_pos.le (by ring)

/-! ### Zero-Fixed Slices $P^J$ and Rank Lower Bound for Canonical Lift-and-Project -/
/-- The zero-fixed coordinate slice $P^J = P \cap \{x \mid \forall j \in J, x_j = 0\}$. -/
def zeroSlice {n : Type*} (P : Set (n → ℝ)) (J : Set n) : Set (n → ℝ) := P ∩ {x | ∀ j ∈ J, x j = 0}
/-- Definitional equality for `zeroSlice`. -/
lemma zeroSlice_def {n : Type*} (P : Set (n → ℝ)) (J : Set n) : zeroSlice P J = P ∩ {x | ∀ j ∈ J, x
  j = 0} := rfl
/-- Membership in `zeroSlice P J` holds iff `x ∈ P` and `x j = 0` for all `j ∈ J`. -/
@[simp, grind =] lemma mem_zeroSlice_iff {n : Type*} {P : Set (n → ℝ)} {J : Set n} {x : n → ℝ} : x
  ∈ zeroSlice P J ↔ x ∈ P ∧ ∀ j ∈ J, x j = 0 := Iff.rfl
/-- Fixing no coordinates to zero leaves `P` unchanged. -/
@[simp] lemma zeroSlice_empty {n : Type*} (P : Set (n → ℝ)) :
    zeroSlice P (∅ : Set n) = P := by ext x; simp
/-- Enlarging `J` shrinks `zeroSlice P J`. -/
lemma zeroSlice_anti {n : Type*} (P : Set (n → ℝ)) {J₁ J₂ : Set n} (h : J₁ ⊆ J₂) : zeroSlice P J₂ ⊆
  zeroSlice P J₁ := fun _ ⟨hxP, hx0⟩ ↦ ⟨hxP, fun j hj ↦ hx0 j (h hj)⟩
/-- `zeroSlice P (insert i J)` equals `zeroSlice P J ∩ {x | x i = 0}`. -/
lemma zeroSlice_insert {n : Type*} (P : Set (n → ℝ)) (i : n) (J : Set n) : zeroSlice P (insert i J)
  = zeroSlice P J ∩ {x | x i = 0} := by
  ext x; simp only [mem_zeroSlice_iff, Set.mem_insert_iff, forall_eq_or_imp, Set.mem_inter_iff,
    Set.mem_ofPred_eq]; tauto
/-- `zeroSlice P J` is convex whenever `P` is convex. -/
theorem convex_zeroSlice {n : Type*} {P : Set (n → ℝ)} (hP : Convex ℝ P) (J : Set n) : Convex ℝ
  (zeroSlice P J) := by
  rw [zeroSlice_def, show {x : n → ℝ | ∀ j ∈ J, x j = 0} = ⋂ j ∈ J, {x | x j = 0} by ext; simp]
  exact hP.inter (convex_iInter₂ fun j _ ↦ convex_coord_hyperplane j 0)
private noncomputable def zeroSubspace {n : Type*} (J : Finset n) : Submodule ℝ (n → ℝ) where
  carrier := {v | ∀ j ∈ J, v j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hv j hj := by simp [hv j hj]
private lemma finrank_zeroSubspace {n : Type*} [Fintype n] (J : Finset n) : Module.finrank ℝ
  (zeroSubspace J) = Fintype.card n - J.card := by
  classical
  let e : zeroSubspace J ≃ₗ[ℝ] ({i : n // i ∉ J} → ℝ) :=
    { toFun := fun v u ↦ v.1 u.1
      invFun := fun f ↦ ⟨fun i ↦ if hi : i ∉ J then f ⟨i, hi⟩ else 0, fun j hj ↦ by simp [hj]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ J <;> simp [hi, hv i]
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe]
private lemma vectorSpan_le_zeroSubspace {n : Type*} {S : Set (n → ℝ)} {J : Finset n} (hS : ∀ x ∈
  S, ∀ j ∈ J, x j = 0) : vectorSpan ℝ S ≤ zeroSubspace J := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩ j hj
  change x j - y j = 0; rw [hS x hx j hj, hS y hy j hj, sub_self]
private lemma forall_zero_of_mem_integerHull_zeroSlice {n : Type*} {P : Set (n → ℝ)} {J : Finset n}
  {x : n → ℝ} (hx : x ∈ integerHull (zeroSlice P J)) : ∀ j ∈ J, x j = 0 := (convexHull_min (fun _
  hz j hj ↦ hz.1.2 j hj) (zeroSubspace J).convex : integerHull (zeroSlice P J) ⊆ (zeroSubspace J :
  Set (n → ℝ))) hx
private lemma affineDim_integerHull_zeroSlice_le {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J :
  Finset n) : Convex.affineDim (integerHull (zeroSlice P J)) ≤ Fintype.card n - J.card := by
  rw [Convex.affineDim_def, ← finrank_zeroSubspace J]
  exact Submodule.finrank_mono (vectorSpan_le_zeroSubspace fun _ hx ↦
    forall_zero_of_mem_integerHull_zeroSlice hx)
private lemma affineDim_lt_of_outside_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] {A B : Set E} (hAB : A ⊆ B) (hAne : A.Nonempty) {y : E} (hyB : y ∈ B)
  (hy_not : y ∉ affineSpan ℝ A) : Convex.affineDim A + 1 ≤ Convex.affineDim B := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hv_not : y -ᵥ a₀ ∉ vectorSpan ℝ A := fun hv ↦ hy_not <| vsub_vadd y a₀ ▸
    AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ A ▸ hv) (subset_affineSpan ℝ A
    ha₀)
  have hle : vectorSpan ℝ A ⊔ Submodule.span ℝ {y -ᵥ a₀} ≤ vectorSpan ℝ B := sup_le
    (vectorSpan_mono ℝ hAB) ((Submodule.span_singleton_le_iff_mem _ _).mpr (vsub_mem_vectorSpan ℝ
    hyB (hAB ha₀)))
  have hinf : vectorSpan ℝ A ⊓ Submodule.span ℝ {y -ᵥ a₀} = ⊥ := eq_bot_iff.mpr fun v ⟨hvA, hvs⟩ ↦
    by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvs
      by_cases hr : r = 0
      · simp [hr]
      · exact False.elim <| hv_not <| by
          simpa [inv_smul_smul₀ hr] using (vectorSpan ℝ A).smul_mem r⁻¹ hvA
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ A) (Submodule.span ℝ {y -ᵥ
    a₀})
  have hne0 : y -ᵥ a₀ ≠ 0 := fun h0 ↦ hv_not (h0 ▸ (vectorSpan ℝ A).zero_mem)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hadd
  rw [Convex.affineDim_def, Convex.affineDim_def, ← hadd]; exact Submodule.finrank_mono hle
private lemma isFace_hyperplane_of_valid {n : Type*} [Fintype n] {Q : Set (n → ℝ)} {c : n → ℝ} {δ :
  ℝ} (hvalid : ∀ x ∈ Q, δ ≤ c ⬝ᵥ x) : Convex.IsFace Q {x ∈ Q | c ⬝ᵥ x = δ} := by
  rw [Convex.isFace_iff]; rintro ⟨x₀, hx₀Q, hx₀eq⟩
  let φ : StrongDual ℝ (n → ℝ) := -∑ i : n, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n
    ↦ ℝ) i
  have hφ (y : n → ℝ) : φ y = -(c ⬝ᵥ y) := by simp [φ, dotProduct]
  refine ⟨φ, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxQ, hxeq⟩; refine ⟨hxQ, fun y hyQ ↦ ?_⟩
    rw [hφ, hφ, hxeq, neg_le_neg_iff]; exact hvalid y hyQ
  · rintro x ⟨hxQ, hmax⟩; have h2 := hmax x₀ hx₀Q; rw [hφ, hφ, hx₀eq, neg_le_neg_iff] at h2
    exact ⟨hxQ, le_antisymm h2 (hvalid x hxQ)⟩
private lemma linearMap_eq_of_mem_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
  (L : E →ₗ[ℝ] ℝ) {δ : ℝ} (hS : ∀ x ∈ S, L x = δ) {z : E} (hz : z ∈ affineSpan ℝ S) : L z = δ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [(affineSpan_eq_bot ℝ).mpr rfl] at hz; exact False.elim hz
  · have hm := (affineSpan_le.mpr fun x hx ↦ show L (x - x₀) = 0 by simp [hS x hx, hS x₀ hx₀] :
      affineSpan ℝ S ≤ AffineSubspace.mk' x₀ (LinearMap.ker L.toAffineMap.linear)) hz
    change L (z - x₀) = 0 at hm; linarith [map_sub L z x₀, hS x₀ hx₀]
private lemma affineSpan_le_coord_zero {n : Type*} {S : Set (n → ℝ)} {i : n}
    (hS : ∀ x ∈ S, x i = 0) {z : n → ℝ} (hz : z ∈ affineSpan ℝ S) : z i = 0 :=
  linearMap_eq_of_mem_affineSpan (LinearMap.proj i) hS hz
private lemma dotProduct_eq_of_mem_affineSpan {n : Type*} [Fintype n] {S : Set (n → ℝ)} {c : n → ℝ}
    {δ : ℝ} (hS : ∀ x ∈ S, c ⬝ᵥ x = δ) {z : n → ℝ} (hz : z ∈ affineSpan ℝ S) : c ⬝ᵥ z = δ := by
  simpa [dotProduct] using linearMap_eq_of_mem_affineSpan (∑ i : n, c i •
    LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) (by simpa [dotProduct] using hS) hz
/-- **Downward slice-dimension and facet propagation**: if `P ⊆ [0, 1]^n` has full-dimensional
integer hull `P_I` with facet `{x ∈ P_I | c ⬝ᵥ x = δ}`, `1 ≤ t < Fintype.card n`, and every `J :
Finset n` of size `Fintype.card n - t` has `affineDim (P^J)_I = t` and facet `{x ∈ (P^J)_I | c ⬝ᵥ x
= δ}`, then the same holds when `J.card ≤ Fintype.card n - t`. -/
theorem claim_smaller_J {n : Type*} [Fintype n] {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox 0 1)
  (hdimP : Convex.affineDim (integerHull P) = Fintype.card n) {c : n → ℝ} {δ : ℝ} (hvalid : ∀ x ∈
  integerHull P, δ ≤ c ⬝ᵥ x) (hfacetP : Convex.IsFacet (integerHull P) {x ∈ integerHull P | c ⬝ᵥ x
  = δ}) {t : ℕ} (ht_pos : 1 ≤ t) (ht_lt : t < Fintype.card n) (hJ_dim : ∀ J : Finset n, J.card =
  Fintype.card n - t → Convex.affineDim (integerHull (zeroSlice P J)) = Fintype.card n - J.card)
  (hJ_facet : ∀ J : Finset n, J.card = Fintype.card n - t → Convex.IsFacet (integerHull (zeroSlice
  P J)) {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ}) (J : Finset n) (hJ_le : J.card ≤
  Fintype.card n - t) : Convex.affineDim (integerHull (zeroSlice P J)) = Fintype.card n - J.card ∧
  Convex.IsFacet (integerHull (zeroSlice P J)) {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} := by
  classical
  suffices hind : ∀ (d : ℕ) (J : Finset n), J.card = (Fintype.card n - t) - d → d ≤ Fintype.card n
    - t → Convex.affineDim (integerHull (zeroSlice P J)) = Fintype.card n - J.card ∧ Convex.IsFacet
    (integerHull (zeroSlice P J)) {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} from hind
    ((Fintype.card n - t) - J.card) J (by omega) (by omega)
  intro d; induction d with
  | zero => intro J hJ _; rw [Nat.sub_zero] at hJ; exact ⟨hJ_dim J hJ, hJ_facet J hJ⟩
  | succ d ih =>
    intro J hJ hd_le; let k : ℕ := t + d
    have hcompl_card : (Finset.univ \ J).card = k + 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨i, hi_sdiff⟩ : (Finset.univ \ J).Nonempty := Finset.card_pos.mp (by omega)
    have hi_notJ : i ∉ J := (Finset.mem_sdiff.mp hi_sdiff).2
    obtain ⟨i', hi'_erase⟩ : ((Finset.univ \ J).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi_sdiff, hcompl_card]; omega
    have hi'_ne : i' ≠ i := (Finset.mem_erase.mp hi'_erase).1
    have hi'_notJ : i' ∉ J := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi'_erase).2).2
    let J' : Finset n := insert i J; let J'' : Finset n := insert i' J
    have hJ'_card : J'.card = (Fintype.card n - t) - d := by
      rw [Finset.card_insert_of_notMem hi_notJ]; omega
    have hJ''_card : J''.card = (Fintype.card n - t) - d := by
      rw [Finset.card_insert_of_notMem hi'_notJ]; omega
    obtain ⟨hdimJ', hfacetJ'⟩ := ih J' hJ'_card (by omega)
    obtain ⟨hdimJ'', _⟩ := ih J'' hJ''_card (by omega)
    have hdimJ'_eq : Convex.affineDim (integerHull (zeroSlice P J')) = k := by
      rw [hdimJ', Finset.card_insert_of_notMem hi_notJ]; omega
    have hdimJ''_eq : Convex.affineDim (integerHull (zeroSlice P J'')) = k := by
      rw [hdimJ'', Finset.card_insert_of_notMem hi'_notJ]; omega
    obtain ⟨x'', hx''_mem, hx''_ne0⟩ : ∃ x'' ∈ integerHull (zeroSlice P J''), x'' i ≠ 0 := by
      by_contra hall0; push Not at hall0
      have hsub : vectorSpan ℝ (integerHull (zeroSlice P J'')) ≤ zeroSubspace (insert i J'') :=
        vectorSpan_le_zeroSubspace fun x hx j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸
        hall0 x hx) (forall_zero_of_mem_integerHull_zeroSlice hx j)
      have hle_dim : Convex.affineDim (integerHull (zeroSlice P J'')) ≤ Fintype.card n - (insert i
        J'').card := by
        rw [Convex.affineDim_def, ← finrank_zeroSubspace (insert i J'')]
        exact Submodule.finrank_mono hsub
      have hi_notJ'' : i ∉ J'' := by simp [J'', hi'_ne.symm, hi_notJ]
      rw [hdimJ''_eq, Finset.card_insert_of_notMem hi_notJ'', Finset.card_insert_of_notMem
        hi'_notJ] at hle_dim; omega
    have hQJ'_sub := integerHull_mono (zeroSlice_anti P (Finset.subset_insert i J))
    have hQJ''_sub := integerHull_mono (zeroSlice_anti P (Finset.subset_insert i' J))
    have hx''_notSpan : x'' ∉ affineSpan ℝ (integerHull (zeroSlice P J')) := fun hmem ↦ hx''_ne0 <|
      affineSpan_le_coord_zero (fun _ hx ↦ forall_zero_of_mem_integerHull_zeroSlice hx i
      (Finset.mem_insert_self i J)) hmem
    have hdimJ_ge : k + 1 ≤ Convex.affineDim (integerHull (zeroSlice P J)) := hdimJ'_eq ▸
      affineDim_lt_of_outside_affineSpan hQJ'_sub (hfacetJ'.2.1.mono hfacetJ'.1.subset) (hQJ''_sub
      hx''_mem) hx''_notSpan
    have hdimJ_eq : Convex.affineDim (integerHull (zeroSlice P J)) = k + 1 :=
      le_antisymm (by have := affineDim_integerHull_zeroSlice_le P J; omega) hdimJ_ge
    have hFJ_face := isFace_hyperplane_of_valid (Q := integerHull (zeroSlice P J)) (c := c) (δ := δ)
      fun x hx ↦ hvalid x (integerHull_mono Set.inter_subset_left hx)
    have hFJ'_sub : {x ∈ integerHull (zeroSlice P J') | c ⬝ᵥ x = δ} ⊆ {x ∈ integerHull (zeroSlice P
      J) | c ⬝ᵥ x = δ} := fun _ ⟨hx, hcx⟩ ↦ ⟨hQJ'_sub hx, hcx⟩
    have hFJ_ne := hfacetJ'.2.1.mono hFJ'_sub
    obtain ⟨y_strict, hy_QJ', hy_ne_δ⟩ : ∃ y ∈ integerHull (zeroSlice P J'), c ⬝ᵥ y ≠ δ := by
      by_contra hall_eq; push Not at hall_eq
      exact hfacetJ'.2.2.1 (Set.Subset.antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ⟨hx, hall_eq x hx⟩)
    have hFJ_ne_QJ : {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} ≠ integerHull (zeroSlice P J)
      := fun heq ↦ hy_ne_δ ((heq ▸ hQJ'_sub hy_QJ' : y_strict ∈ {x ∈ _ | _})).2
    have hdimFJ_le : Convex.affineDim {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} ≤ k := by
      have h1 := affineDim_lt_of_outside_affineSpan (Set.sep_subset _ _) hFJ_ne (hQJ'_sub hy_QJ')
        fun hmem ↦ hy_ne_δ (dotProduct_eq_of_mem_affineSpan (fun _ hx ↦ (hx : _ ∧ _).2) hmem); omega
    have hdimFJ_ge : k ≤ Convex.affineDim {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} := by
      by_contra hlt_k; push Not at hlt_k
      have hFJ_zero : ∀ z ∈ {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ}, z = 0 := by
        intro z hzFJ; ext u; by_cases huJ : u ∈ J
        · exact forall_zero_of_mem_integerHull_zeroSlice hzFJ.1 u huJ
        · let Ju : Finset n := insert u J
          obtain ⟨hdimJu, hfacetJu⟩ := ih Ju (by rw [Finset.card_insert_of_notMem huJ]; omega)
            (by omega)
          let FJu : Set (n → ℝ) := {x ∈ integerHull (zeroSlice P Ju) | c ⬝ᵥ x = δ}
          have hFJu_sub : FJu ⊆ {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} := fun _ ⟨hx, hcx⟩ ↦
            ⟨integerHull_mono (zeroSlice_anti P (Finset.subset_insert u J)) hx, hcx⟩
          have hdimFJu : Convex.affineDim FJu = k - 1 := by
            have hadd := hfacetJu.2.2.2; rw [hdimJu, Finset.card_insert_of_notMem huJ] at hadd
            change Convex.affineDim FJu + 1 = Fintype.card n - (J.card + 1) at hadd; omega
          have hdimFJ_eq : Convex.affineDim {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} = k - 1
            := by have := Convex.affineDim_mono hFJu_sub; omega
          have hspan_eq := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hFJu_sub) (by rw [←
            Convex.affineDim_def, ← Convex.affineDim_def, hdimFJu, hdimFJ_eq])
          obtain ⟨p₀, hp₀⟩ := hfacetJu.2.1
          have hv : z -ᵥ p₀ ∈ vectorSpan ℝ FJu := hspan_eq ▸ vsub_mem_vectorSpan ℝ hzFJ
            (hFJu_sub hp₀)
          exact affineSpan_le_coord_zero (fun _ (hx : _ ∧ _) ↦
            forall_zero_of_mem_integerHull_zeroSlice hx.1 u (Finset.mem_insert_self u J))
            (vsub_vadd z p₀ ▸ AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ FJu
            ▸ hv) (subset_affineSpan ℝ FJu hp₀))
      obtain ⟨z₀, hz₀FJ⟩ := hFJ_ne
      have h0_FJ : (0 : n → ℝ) ∈ {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} := hFJ_zero z₀
        hz₀FJ ▸ hz₀FJ
      have hδ_zero : δ = 0 := by simpa using h0_FJ.2.symm
      have hdimFJ_zero : Convex.affineDim {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} = 0 :=
        Convex.affineDim_eq_zero_iff_subsingleton.mpr fun a ha b hb ↦ by
          rw [hFJ_zero a ha, hFJ_zero b hb]
      have hk_one : k = 1 := by
        have hadd := hfacetJ'.2.2.2; have := Convex.affineDim_mono hFJ'_sub
        rw [hdimJ'_eq] at hadd; omega
      have ht_one : t = 1 := by omega
      have hc_pos : ∀ r : n, 0 < c r := fun r ↦ by
        let Kr : Finset n := Finset.univ.erase r
        have hKr_card : Kr.card = Fintype.card n - t := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ht_one]
        have hdimKr : Convex.affineDim (integerHull (zeroSlice P Kr)) = 1 := by
          rw [hJ_dim Kr hKr_card, hKr_card]; omega
        have hfacetKr := hJ_facet Kr hKr_card
        have hpair : zeroSlice P Kr ∩ intPoints n ⊆ {0, Pi.single r 1} := by
          rintro x ⟨⟨hxP, hxKr⟩, hxInt⟩
          rcases zero_or_one_of_mem_piBox_intPoints (hP hxP) hxInt r with h0 | h1
          · left; ext u; by_cases hur : u = r <;>
              [simp [hur, h0]; exact hxKr u (Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩)]
          · right; ext u; by_cases hur : u = r <;> [simp [hur, h1];
              simpa [Pi.single_eq_of_ne hur] using hxKr u (Finset.mem_erase.mpr
                ⟨hur, Finset.mem_univ u⟩)]
        have her_mem : Pi.single r (1 : ℝ) ∈ zeroSlice P Kr ∩ intPoints n := by
          by_contra hnot
          have hsub0 : zeroSlice P Kr ∩ intPoints n ⊆ {(0 : n → ℝ)} := fun x hx ↦ (hpair hx).elim
            id fun h1 ↦ False.elim (hnot (h1 ▸ hx))
          have hle0 := Convex.affineDim_mono ((convexHull_mono hsub0).trans (convex_singleton (𝕜 :=
            ℝ) (0 : n → ℝ)).convexHull_eq.le)
          rw [Convex.affineDim_singleton, ← integerHull_def, hdimKr] at hle0; omega
        have hcr_nn : 0 ≤ c r := by
          simpa [hδ_zero] using hvalid (Pi.single r 1) (integerHull_mono Set.inter_subset_left
            (subset_convexHull ℝ _ her_mem))
        refine lt_of_le_of_ne hcr_nn fun hcr0 ↦ hfacetKr.2.2.1
          (Set.Subset.antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ⟨hx, ?_⟩)
        rw [hδ_zero]; change x ∈ {y : n → ℝ | c ⬝ᵥ y = 0}
        refine convexHull_min (s := zeroSlice P Kr ∩ intPoints n) (fun y hy ↦ ?_) (fun a ha b hb _
          _ _ _ _ ↦ ?_) hx
        · rcases hpair hy with rfl | rfl <;> simp [← hcr0]
        · simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at ha hb ⊢
          rw [ha, hb]; ring
      have hFP_sub : {x ∈ integerHull P | c ⬝ᵥ x = δ} ⊆ {(0 : n → ℝ)} := fun x ⟨hxP_I, hcx⟩ ↦ by
        have hx_box := (integerHull_mono hP).trans (integerHull_subset_of_convex
          (convex_piBox_zero_one n)) hxP_I
        rw [hδ_zero] at hcx
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hc_pos r).le (hx_box
          r).1).mp hcx
        ext r; exact (mul_eq_zero.mp (hall0 r (Finset.mem_univ r))).resolve_left (hc_pos r).ne'
      have hdimFP_zero : Convex.affineDim {x ∈ integerHull P | c ⬝ᵥ x = δ} = 0 :=
        Nat.eq_zero_of_le_zero (Convex.affineDim_singleton (0 : n → ℝ) ▸ Convex.affineDim_mono
        hFP_sub)
      have haddP := hfacetP.2.2.2; rw [hdimFP_zero, hdimP] at haddP; omega
    have := le_antisymm hdimFJ_le hdimFJ_ge; exact ⟨by omega, hFJ_face, hFJ_ne, hFJ_ne_QJ, by omega⟩
/-- **Rank lower bound for canonical lift-and-project (strict violation form)**: let `P ⊆ [0, 1]^n`
be convex with full-dimensional `P_I`, facet `c ⬝ᵥ x ≥ δ`, and `2 ≤ t < Fintype.card n`. If every
`J : Finset n` with `J.card = Fintype.card n - t` satisfies slice dimension `t`, facet `{x ∈
(P^J)_I | c ⬝ᵥ x = δ}`, and fractional violation `∃ xJ ∈ P^J, c ⬝ᵥ xJ < δ`, then there exists `x̄ ∈
iteratedLiftAndProject (Fintype.card n - t) P` satisfying `c ⬝ᵥ x̄ < δ`. -/
theorem exists_lt_on_iteratedLiftAndProject {n : Type*} [Fintype n] {P : Set (n → ℝ)} (hP_conv :
  Convex ℝ P) (hP_box : P ⊆ Convex.piBox 0 1) (hdimP : Convex.affineDim (integerHull P) =
  Fintype.card n) {c : n → ℝ} {δ : ℝ} (hvalid : ∀ x ∈ integerHull P, δ ≤ c ⬝ᵥ x) (hfacetP :
  Convex.IsFacet (integerHull P) {x ∈ integerHull P | c ⬝ᵥ x = δ}) {t : ℕ} (ht_two : 2 ≤ t) (ht_lt
  : t < Fintype.card n) (hJ_dim : ∀ J : Finset n, J.card = Fintype.card n - t → Convex.affineDim
  (integerHull (zeroSlice P J)) = Fintype.card n - J.card) (hJ_facet : ∀ J : Finset n, J.card =
  Fintype.card n - t → Convex.IsFacet (integerHull (zeroSlice P J)) {x ∈ integerHull (zeroSlice P
  J) | c ⬝ᵥ x = δ}) (hJ_viol : ∀ J : Finset n, J.card = Fintype.card n - t → ∃ xJ ∈ zeroSlice P J,
  c ⬝ᵥ xJ < δ) : ∃ xbar ∈ iteratedLiftAndProject (Fintype.card n - t) P, c ⬝ᵥ xbar < δ := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  suffices hind : ∀ (d : ℕ) (J : Finset n), J.card = (Fintype.card n - t) - d → d ≤ Fintype.card n
    - t → ∃ xJ ∈ iteratedLiftAndProject d (zeroSlice P J), c ⬝ᵥ xJ < δ by
    obtain ⟨xbar, hxbar, hlt⟩ := hind (Fintype.card n - t) ∅ (by simp) le_rfl
    rw [Finset.coe_empty, zeroSlice_empty] at hxbar; exact ⟨xbar, hxbar, hlt⟩
  intro d; induction d with
  | zero => intro J hJ _; rw [Nat.sub_zero] at hJ; simpa using hJ_viol J hJ
  | succ d ih =>
    intro J hJ hd_le; let k : ℕ := t + d
    obtain ⟨hdimQJ, hfacetFJ⟩ :=
      claim_smaller_J hP_box hdimP hvalid hfacetP (by omega) ht_lt hJ_dim hJ_facet J (by omega)
    have hdimFJ : Convex.affineDim {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ} = k := by
      have hadd := hfacetFJ.2.2.2; omega
    let ι := {u : n // u ∉ J}
    have hcard_ι : Fintype.card ι = k + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
    have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let proj : (n → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun x u ↦ x u.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ext0 : (ι → ℝ) →ₗ[ℝ] (n → ℝ) :=
      { toFun := fun y j ↦ if hj : j ∉ J then y ⟨j, hj⟩ else 0
        map_add' := fun a b ↦ funext fun j ↦ by by_cases hj : j ∈ J <;> simp [hj]
        map_smul' := fun r a ↦ funext fun j ↦ by by_cases hj : j ∈ J <;> simp [hj] }
    have hproj_ext0 (y : ι → ℝ) : proj (ext0 y) = y := funext fun ⟨j, hj⟩ ↦ by simp [proj, ext0, hj]
    have hext0_proj {x : n → ℝ} (hx : ∀ j ∈ J, x j = 0) : ext0 (proj x) = x :=
      funext fun j ↦ by by_cases hj : j ∈ J <;> simp [proj, ext0, hj, hx j]
    have hdot_proj {x : n → ℝ} (hx : ∀ j ∈ J, x j = 0) : (-proj c) ⬝ᵥ proj x = -(c ⬝ᵥ x) := by
      have hsub_sum : ∑ j ∈ Finset.univ \ J, c j * x j = ∑ u : ι, c u.1 * x u.1 :=
        Finset.sum_subtype (Finset.univ \ J) (fun u ↦ by simp [Finset.mem_sdiff]) fun j ↦ c j * x j
      have hsum : (∑ u : ι, c u.1 * x u.1) = ∑ j : n, c j * x j := by
        rw [← hsub_sum]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
        have hjJ : j ∈ J := by
          by_contra hnot; exact hj_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
        rw [hx j hjJ, mul_zero]
      simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg hsum
    let FJ : Set (n → ℝ) := {x ∈ integerHull (zeroSlice P J) | c ⬝ᵥ x = δ}; let FJ' := proj '' FJ
    have hext0_FJ' : ext0 '' FJ' = FJ := Set.ext fun x ↦ ⟨fun ⟨_, ⟨z, hzFJ, rfl⟩, hyx⟩ ↦ hyx ▸
      (hext0_proj (forall_zero_of_mem_integerHull_zeroSlice hzFJ.1)).symm ▸ hzFJ, fun hxFJ ↦ ⟨proj
      x, ⟨x, hxFJ, rfl⟩, hext0_proj (forall_zero_of_mem_integerHull_zeroSlice hxFJ.1)⟩⟩
    have hdimFJ' : Module.finrank ℝ (vectorSpan ℝ FJ') = k := by
      have hmap1 : Submodule.map proj (vectorSpan ℝ FJ) = vectorSpan ℝ FJ' := by
        simpa using proj.toAffineMap.map_vectorSpan (s := FJ)
      have hmap2 : Submodule.map ext0 (vectorSpan ℝ FJ') = vectorSpan ℝ FJ := by
        simpa [hext0_FJ'] using ext0.toAffineMap.map_vectorSpan (s := FJ')
      refine le_antisymm ?_ ?_ <;> [rw [← hdimFJ, Convex.affineDim_def, ← hmap1];
        rw [← hdimFJ, Convex.affineDim_def, ← hmap2]] <;> exact Submodule.finrank_map_le _ _
    obtain ⟨tSet, ht_sub, ht_span, ht_aff⟩ := exists_affineIndependent ℝ (ι → ℝ) FJ'
    have ht_fin : Finite tSet := (finiteDimensional_iff_finite ℝ ht_aff).mp inferInstance
    let _ : Fintype tSet := Fintype.ofFinite tSet
    have ht_ne : Nonempty tSet := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have ht_empty : tSet = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hempty.elim ⟨x, hx⟩
      obtain ⟨p₀, hp₀⟩ := hfacetFJ.2.1.image proj
      have hp₀_mem : p₀ ∈ affineSpan ℝ tSet := ht_span.symm ▸ subset_affineSpan ℝ FJ' hp₀
      rw [ht_empty, (affineSpan_eq_bot ℝ).mpr rfl] at hp₀_mem; exact hp₀_mem
    have hcard_t : Fintype.card tSet = Fintype.card ι := by
      have h1 := ht_aff.finrank_vectorSpan_add_one
      rw [Subtype.range_coe, ← direction_affineSpan, ht_span, direction_affineSpan, hdimFJ'] at h1
      change k + 1 = Fintype.card tSet at h1; omega
    let eqv : ι ≃ tSet := Fintype.equivOfCardEq hcard_t.symm; let s : ι → (ι → ℝ) := (eqv · |>.1)
    have hs_aff : AffineIndependent ℝ s := ht_aff.comp_embedding eqv.toEmbedding
    have hs_mem_FJ (u : ι) : ext0 (s u) ∈ FJ := hext0_FJ' ▸ ⟨s u, ht_sub (eqv u).2, rfl⟩
    have hs_eq (u : ι) : (-proj c) ⬝ᵥ s u = -δ := by
      rw [← hproj_ext0 (s u), hdot_proj (forall_zero_of_mem_integerHull_zeroSlice
        (hs_mem_FJ u).1), (hs_mem_FJ u).2]
    have h_ih_u (u : ι) : ∃ xu ∈ iteratedLiftAndProject d (zeroSlice P (insert u.1 J : Finset n)),
      c ⬝ᵥ xu < δ := ih (insert u.1 J) (by rw [Finset.card_insert_of_notMem u.2]; omega) (by omega)
    choose xw hxw_mem hxw_lt using h_ih_u
    have hxw_zero (u : ι) : ∀ j ∈ J, xw u j = 0 := fun j hj ↦
      (iteratedLiftAndProject_subset_of_convex d (convex_zeroSlice hP_conv _) (hxw_mem u)).2 j
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
    let R : Set (ι → ℝ) := Set.range fun u : ι ↦ proj (xw u)
    let b' : ℝ := Finset.univ.inf' Finset.univ_nonempty fun u : ι ↦ -(c ⬝ᵥ xw u)
    have hbb' : -δ < b' := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ neg_lt_neg
      (hxw_lt u)
    have hR_ge : ∀ r ∈ R, b' ≤ (-proj c) ⬝ᵥ r := by
      rintro _ ⟨u, rfl⟩; rw [hdot_proj (hxw_zero u)]; exact Finset.inf'_le _ (Finset.mem_univ u)
    have ha_ne : -proj c ≠ 0 := fun h0 ↦ by
      have h1 := hs_eq hne_ι.some; have h2 := hR_ge (proj (xw hne_ι.some)) ⟨hne_ι.some, rfl⟩
      rw [h0, zero_dotProduct] at h1 h2; linarith
    obtain ⟨ybar, hybar_mem, hybar_gt⟩ := height_lemma ha_ne hs_aff hs_eq hbb' (Set.finite_range
      _).isBounded (Set.range_nonempty _) hR_ge
    let xbar : n → ℝ := ext0 ybar
    have hxbar_lt : c ⬝ᵥ xbar < δ := by
      have h1 := hdot_proj (x := xbar) fun j hj ↦ by simp [xbar, ext0, hj]
      rw [hproj_ext0] at h1; linarith
    refine ⟨xbar, ?_, hxbar_lt⟩
    have hPJ_box : zeroSlice P J ⊆ Convex.piBox 0 1 := Set.inter_subset_left.trans hP_box
    rw [iteratedLiftAndProject_succ_eq_iInter hPJ_box d, Set.mem_iInter]
    have hxbar_compl (u : ι) : xbar ∈ convexHull ℝ (iteratedLiftAndProject d (zeroSlice P J ∩ {x |
      x u.1 = 0}) ∪ iteratedLiftAndProject d (zeroSlice P J ∩ {x | x u.1 = 1})) := by
      have hxbar_in : xbar ∈ convexHull ℝ (ext0 '' (Set.range s ∪ {proj (xw u)})) :=
        ext0.image_convexHull _ ▸ ⟨ybar, Set.mem_iInter₂.mp hybar_mem (proj (xw u)) ⟨u, rfl⟩, rfl⟩
      refine convexHull_min ?_ (convex_convexHull ℝ _) hxbar_in
      rintro _ ⟨w, ⟨v, rfl⟩ | hw_eq, rfl⟩
      · refine convexHull_min (s := zeroSlice P J ∩ intPoints n) (fun z ⟨hzPJ, hzInt⟩ ↦
          subset_convexHull ℝ _ ?_) (convex_convexHull ℝ _) (hs_mem_FJ v).1
        rcases zero_or_one_of_mem_piBox_intPoints (hPJ_box hzPJ) hzInt u.1 with h0 | h1
        · exact Or.inl <| integerHull_subset_iteratedLiftAndProject (Set.inter_subset_left.trans
            hPJ_box) (Or.inr ((convex_zeroSlice hP_conv _).inter (convex_coord_hyperplane u.1 0)))
            (subset_convexHull ℝ _ ⟨⟨hzPJ, h0⟩, hzInt⟩)
        · exact Or.inr <| integerHull_subset_iteratedLiftAndProject (Set.inter_subset_left.trans
            hPJ_box) (Or.inr ((convex_zeroSlice hP_conv _).inter (convex_coord_hyperplane u.1 1)))
            (subset_convexHull ℝ _ ⟨⟨hzPJ, h1⟩, hzInt⟩)
      · rw [Set.mem_singleton_iff.mp hw_eq, hext0_proj (hxw_zero u)]
        exact subset_convexHull ℝ _ (Or.inl (by
          simpa [Finset.coe_insert, zeroSlice_insert P u.1 J] using hxw_mem u))
    intro i; by_cases hiJ : i ∈ J
    · have hxbar_Ld : xbar ∈ iteratedLiftAndProject d (zeroSlice P J) := convexHull_min
        (Set.union_subset (iteratedLiftAndProject_mono d Set.inter_subset_left)
        (iteratedLiftAndProject_mono d Set.inter_subset_left)) (convex_iteratedLiftAndProject
        (Or.inr (convex_zeroSlice hP_conv _))) (hxbar_compl hne_ι.some)
      rw [Set.inter_eq_self_of_subset_left (fun _ hx ↦ hx.2 i hiJ : zeroSlice P J ⊆ _)]
      exact subset_convexHull ℝ _ (Or.inl hxbar_Ld)
    · exact hxbar_compl ⟨i, hiJ⟩
/-- **Rank lower bound for canonical lift-and-project (polytope inequality form)**: for any
polytope `P ⊆ [0, 1]^n` whose integer hull `P_I` is full-dimensional with facet `c ⬝ᵥ x ≥ δ`, if `2
≤ t < Fintype.card n` and every `J : Finset n` of size `Fintype.card n - t` satisfies conditions
(1)–(3), then `iteratedLiftAndProject (Fintype.card n - t) P ≠ integerHull P` and contains a point
strictly violating `c ⬝ᵥ x ≥ δ`. -/
theorem iteratedLiftAndProject_ne_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)} (hP_poly :
  Convex.IsPolytope P) (hP_box : P ⊆ Convex.piBox 0 1) (hdimP : Convex.affineDim (integerHull P) =
  Fintype.card n) {c : n → ℝ} {δ : ℝ} (hvalid : ∀ x ∈ integerHull P, δ ≤ c ⬝ᵥ x) (hfacetP :
  Convex.IsFacet (integerHull P) {x ∈ integerHull P | c ⬝ᵥ x = δ}) {t : ℕ} (ht_two : 2 ≤ t) (ht_lt
  : t < Fintype.card n) (hJ_dim : ∀ J : Finset n, J.card = Fintype.card n - t → Convex.affineDim
  (integerHull (zeroSlice P J)) = Fintype.card n - J.card) (hJ_facet : ∀ J : Finset n, J.card =
  Fintype.card n - t → Convex.IsFacet (integerHull (zeroSlice P J)) {x ∈ integerHull (zeroSlice P
  J) | c ⬝ᵥ x = δ}) (hJ_viol : ∀ J : Finset n, J.card = Fintype.card n - t → ∃ xJ ∈ zeroSlice P J,
  c ⬝ᵥ xJ < δ) : iteratedLiftAndProject (Fintype.card n - t) P ≠ integerHull P ∧ ∃ xbar ∈
  iteratedLiftAndProject (Fintype.card n - t) P, c ⬝ᵥ xbar < δ := by
  obtain ⟨xbar, hxbar, hlt⟩ := exists_lt_on_iteratedLiftAndProject hP_poly.convex hP_box hdimP
    hvalid hfacetP ht_two ht_lt hJ_dim hJ_facet hJ_viol
  exact ⟨fun heq ↦ not_lt_of_ge (hvalid xbar (heq ▸ hxbar)) hlt, xbar, hxbar, hlt⟩
/-- **Inconsistency of `t = 1` in the slice-dimension lower bound**: when `1 < Fintype.card n` and
`P ⊆ [0, 1]^n`, any `(n - 1)`-zero slice `P^J` whose integer hull has affine dimension `1` contains
both `0` and `e_r`, forcing `P^J = (P^J)_I ⊆ P_I` and contradicting `∃ xJ ∈ P^J, c ⬝ᵥ xJ < δ`. -/
theorem lp_lower_bound_contradiction_at_t_eq_one {n : Type*} [Fintype n] (hn : 1 < Fintype.card n)
    {P : Set (n → ℝ)} (hP_box : P ⊆ Convex.piBox 0 1) {c : n → ℝ} {δ : ℝ}
    (hvalid : ∀ x ∈ integerHull P, δ ≤ c ⬝ᵥ x)
    (hJ_dim : ∀ J : Finset n, J.card = Fintype.card n - 1 →
      Convex.affineDim (integerHull (zeroSlice P J)) = Fintype.card n - J.card)
    (hJ_viol : ∀ J : Finset n, J.card = Fintype.card n - 1 →
      ∃ xJ ∈ zeroSlice P J, c ⬝ᵥ xJ < δ) : False := by
  classical
  obtain ⟨r⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let J : Finset n := Finset.univ.erase r
  have hJ : J.card = Fintype.card n - 1 := by simp [J, Finset.card_erase_of_mem]
  let Q : Set (n → ℝ) := zeroSlice P J ∩ intPoints n
  have hQ_sub : Q ⊆ {0, Pi.single r 1} := fun z ⟨⟨hzP, hzJ⟩, hzI⟩ ↦ by
    rcases zero_or_one_of_mem_piBox_intPoints (hP_box hzP) hzI r with h0 | h1
    · exact Or.inl <| funext fun j ↦ by
        by_cases hj : j = r <;> [exact hj ▸ h0; exact hzJ j (by simp [J, hj])]
    · exact Or.inr <| funext fun j ↦ by
        by_cases hj : j = r <;> [simp [hj, h1]; simpa [Pi.single_eq_of_ne hj] using
          hzJ j (by simp [J, hj])]
  have hdim1 : Convex.affineDim (convexHull ℝ Q) = 1 := by
    have h := hJ_dim J hJ; rwa [hJ, show Fintype.card n - (Fintype.card n - 1) = 1 by omega] at h
  have h0Q : (0 : n → ℝ) ∈ Q := by
    by_contra h0; have hle := Convex.affineDim_mono (convexHull_min (s := Q) (fun z hz ↦
      (hQ_sub hz).resolve_left fun hz0 ↦ h0 (hz0 ▸ hz)) (convex_singleton (𝕜 := ℝ) (Pi.single r 1)))
    rw [Convex.affineDim_singleton] at hle; omega
  have h1Q : (Pi.single r 1 : n → ℝ) ∈ Q := by
    by_contra h1; have hle := Convex.affineDim_mono (convexHull_min (s := Q) (fun z hz ↦
      (hQ_sub hz).resolve_right fun hz1 ↦ h1 (hz1 ▸ hz)) (convex_singleton (𝕜 := ℝ) (0 : n → ℝ)))
    rw [Convex.affineDim_singleton] at hle; omega
  obtain ⟨xJ, ⟨hxJP, hxJJ⟩, hlt⟩ := hJ_viol J hJ
  obtain ⟨hxJ0, hxJ1⟩ : 0 ≤ xJ r ∧ xJ r ≤ 1 := hP_box hxJP r
  have hxJ_eq : (1 - xJ r) • (0 : n → ℝ) + (xJ r) • (Pi.single r 1 : n → ℝ) = xJ := funext fun j ↦
    by by_cases hj : j = r <;> [simp [hj]; simp [Pi.single_eq_of_ne hj, hxJJ j (by simp [J, hj])]]
  exact not_lt_of_ge (hvalid xJ <| integerHull_mono Set.inter_subset_left <| hxJ_eq ▸
    (convex_convexHull ℝ Q) (subset_convexHull ℝ Q h0Q) (subset_convexHull ℝ Q h1Q)
      (sub_nonneg.mpr hxJ1) hxJ0 (by ring)) hlt
/-- **Counterexample to superlevel facet wording**: on `P = unitCube (Fin 2)` with `J = ∅`,
`c = Pi.single 0 1`, and `δ = 0`, `δ ≤ c ⬝ᵥ x` holds on `integerHull P`, yet
`{x ∈ P^J | δ ≤ c ⬝ᵥ x}` equals `integerHull P^J` and is not a proper facet. -/
theorem not_isFacet_superlevel_unitCube_fin2 :
    (∀ x ∈ integerHull (unitCube (Fin 2)), (0 : ℝ) ≤ (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ x) ∧
      ¬ Convex.IsFacet (integerHull (zeroSlice (unitCube (Fin 2)) (∅ : Finset (Fin 2))))
        {x ∈ zeroSlice (unitCube (Fin 2)) (∅ : Finset (Fin 2)) |
          (0 : ℝ) ≤ (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ x} := by
  refine ⟨fun x hx ↦ by rw [integerHull_unitCube] at hx; simpa using (mem_unitCube_iff.mp hx 0).1,
    fun hf ↦ ?_⟩
  rw [Finset.coe_empty, zeroSlice_empty, integerHull_unitCube] at hf
  exact hf.2.2.1 (Set.ext fun x ↦ ⟨fun hx ↦ hx.1,
    fun hx ↦ ⟨hx, by simpa using (mem_unitCube_iff.mp hx 0).1⟩⟩)

/-! ### Balas–Ceria–Cornuéjols Sequential Convexification $P_S$ and $B^k(P)$ -/
/-- Balas–Ceria–Cornuéjols sequential convexification $P_S = \mathrm{conv}(\{x \in P \mid \forall j
\in S, x_j \in \{0, 1\}\})$. -/
def seqConvexHull {n : Type*} (P : Set (n → ℝ)) (S : Finset n) : Set (n → ℝ) := convexHull ℝ {x ∈ P
  | ∀ j ∈ S, x j = 0 ∨ x j = 1}
lemma seqConvexHull_def {n : Type*} (P : Set (n → ℝ)) (S : Finset n) : seqConvexHull P S =
  convexHull ℝ {x ∈ P | ∀ j ∈ S, x j = 0 ∨ x j = 1} := rfl
@[simp] lemma seqConvexHull_empty {n : Type*} (P : Set (n → ℝ)) :
    seqConvexHull P ∅ = convexHull ℝ P := by simp [seqConvexHull]
/-- `seqConvexHull P S` is always convex. -/
theorem convex_seqConvexHull {n : Type*} (P : Set (n → ℝ)) (S : Finset n) : Convex ℝ (seqConvexHull
  P S) := convex_convexHull ℝ _
/-- `seqConvexHull` is monotone in `P`. -/
theorem seqConvexHull_mono {n : Type*} {P Q : Set (n → ℝ)} (h : P ⊆ Q) (S : Finset n) :
  seqConvexHull P S ⊆ seqConvexHull Q S := convexHull_mono fun _ ⟨hxP, hxS⟩ ↦ ⟨h hxP, hxS⟩
/-- Enlarging `S` shrinks `seqConvexHull P S`. -/
theorem seqConvexHull_anti {n : Type*} (P : Set (n → ℝ)) {S₁ S₂ : Finset n} (h : S₁ ⊆ S₂) :
  seqConvexHull P S₂ ⊆ seqConvexHull P S₁ := convexHull_mono fun _ ⟨hxP, hxS⟩ ↦ ⟨hxP, fun j hj ↦
  hxS j (h hj)⟩
/-- Whenever `P` is convex, `seqConvexHull P S ⊆ P`. -/
theorem seqConvexHull_subset_of_convex {n : Type*} {P : Set (n → ℝ)} (hP : Convex ℝ P) (S : Finset
  n) : seqConvexHull P S ⊆ P := convexHull_min (fun _ hx ↦ hx.1) hP
/-- For any `P ⊆ [0, 1]^n` and `S : Finset n`, `integerHull P ⊆ seqConvexHull P S`. -/
theorem integerHull_subset_seqConvexHull {n : Type*} {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox 0 1)
  (S : Finset n) : integerHull P ⊆ seqConvexHull P S := convexHull_mono fun _ ⟨hxP, hxInt⟩ ↦ ⟨hxP,
  fun j _ ↦ zero_or_one_of_mem_piBox_intPoints (hP hxP) hxInt j⟩
/-- Singleton sequential convexification coincides with the single-coordinate disjunctive hull. -/
theorem seqConvexHull_singleton {n : Type*} (P : Set (n → ℝ)) (i : n) : seqConvexHull P {i} =
  convexHull ℝ ((P ∩ {x | x i = 0}) ∪ (P ∩ {x | x i = 1})) := by
  rw [seqConvexHull_def]; congr 1; ext x
  simp only [Finset.mem_singleton, forall_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto
/-- Recursive decomposition of `seqConvexHull P (insert i S)` by branching on `x i ∈ {0, 1}`. -/
theorem seqConvexHull_insert {n : Type*} [DecidableEq n] (P : Set (n → ℝ)) (i : n) (S : Finset n) :
  seqConvexHull P (insert i S) = convexHull ℝ (seqConvexHull (P ∩ {x | x i = 0}) S ∪ seqConvexHull
  (P ∩ {x | x i = 1}) S) := by
  have hunion : {x ∈ P | ∀ j ∈ insert i S, x j = 0 ∨ x j = 1} = {x ∈ P ∩ {x | x i = 0} | ∀ j ∈ S, x
    j = 0 ∨ x j = 1} ∪ {x ∈ P ∩ {x | x i = 1} | ∀ j ∈ S, x j = 0 ∨ x j = 1} := by
    ext x; simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]; tauto
  rw [seqConvexHull_def, seqConvexHull_def, seqConvexHull_def, hunion]
  exact Set.Subset.antisymm (convexHull_mono (Set.union_subset_union (subset_convexHull ℝ _)
    (subset_convexHull ℝ _))) (convexHull_min (Set.union_subset (convexHull_mono
    Set.subset_union_left) (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
/-- The Balas–Ceria–Cornuéjols $k$-variable operator $B^k(P) = \bigcap_{|S| = k} P_S$. -/
def bccOp {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  ⋂ (S : Finset n) (_ : S.card = k), seqConvexHull P S
lemma bccOp_def {n : Type*} (k : ℕ) (P : Set (n → ℝ)) :
    bccOp k P = ⋂ (S : Finset n) (_ : S.card = k), seqConvexHull P S := rfl
@[simp, grind =]
lemma mem_bccOp_iff {n : Type*} {k : ℕ} {P : Set (n → ℝ)} {x : n → ℝ} : x ∈ bccOp k P ↔ ∀ S :
  Finset n, S.card = k → x ∈ seqConvexHull P S := Set.mem_iInter₂
/-- `bccOp k P` is always convex. -/
theorem convex_bccOp {n : Type*} (k : ℕ) (P : Set (n → ℝ)) : Convex ℝ (bccOp k P) := convex_iInter₂
  fun S _ ↦ convex_seqConvexHull P S
/-- `bccOp k` is monotone with respect to set inclusion. -/
theorem bccOp_mono {n : Type*} (k : ℕ) {P Q : Set (n → ℝ)} (h : P ⊆ Q) : bccOp k P ⊆ bccOp k Q :=
  Set.iInter₂_mono fun S _ ↦ seqConvexHull_mono h S
/-- At `k = 0`, `bccOp 0 P = convexHull ℝ P`. -/
@[simp] theorem bccOp_zero {n : Type*} (P : Set (n → ℝ)) :
    bccOp 0 P = convexHull ℝ P := by ext x; simp [Finset.card_eq_zero]
/-- At `k = 1`, `bccOp 1 P` equals `liftAndProject P`. -/
theorem bccOp_one_eq_liftAndProject {n : Type*} (P : Set (n → ℝ)) : bccOp 1 P = liftAndProject P :=
  by
  ext x; rw [mem_bccOp_iff, mem_liftAndProject_iff]
  refine ⟨fun hx i ↦ by rw [← seqConvexHull_singleton]; exact hx {i} (Finset.card_singleton i),
    fun hx S hS ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS; rw [seqConvexHull_singleton]; exact hx i
/-- For `k ≤ Fintype.card n` and convex `P`, `bccOp k P ⊆ P`. -/
theorem bccOp_subset_of_convex {n : Type*} [Fintype n] {k : ℕ} (hk : k ≤ Fintype.card n) {P : Set
  (n → ℝ)} (hP : Convex ℝ P) : bccOp k P ⊆ P := by
  obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n)) (by simpa
    using hk)
  exact fun _ hx ↦ seqConvexHull_subset_of_convex hP S (mem_bccOp_iff.mp hx S hcard)
/-- For any `P ⊆ [0, 1]^n` and `k : ℕ`, `integerHull P ⊆ bccOp k P`. -/
theorem integerHull_subset_bccOp {n : Type*} (k : ℕ) {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox 0 1)
  : integerHull P ⊆ bccOp k P := Set.subset_iInter₂ fun S _ ↦ integerHull_subset_seqConvexHull hP S
/-- At `k = Fintype.card n`, `bccOp (Fintype.card n) P = integerHull P` for any `P ⊆ [0, 1]^n`. -/
theorem bccOp_card_eq_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)} (hP : P ⊆ Convex.piBox
  0 1) : bccOp (Fintype.card n) P = integerHull P := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (integerHull_subset_bccOp _ hP)
  have hx_univ := mem_bccOp_iff.mp hx Finset.univ Finset.card_univ
  rw [seqConvexHull_def] at hx_univ
  exact (convexHull_mono fun z hz ↦ ⟨hz.1, mem_intPoints_of_forall_zero_or_one fun i ↦ hz.2 i
    (Finset.mem_univ i)⟩ : convexHull ℝ {z ∈ P | ∀ j ∈ (Finset.univ : Finset n), z j = 0 ∨ z j = 1}
    ⊆ integerHull P) hx_univ
/-- **Inclusion of iterated canonical lift-and-project inside sequential convexification**: for
every `P ⊆ [0, 1]^n` and every `k : ℕ`, $L^k(P) \subseteq B^k(P)$. -/
theorem iteratedLiftAndProject_subset_bccOp {n : Type*} (k : ℕ) {P : Set (n → ℝ)} (hP : P ⊆
  Convex.piBox 0 1) : iteratedLiftAndProject k P ⊆ bccOp k P := by
  classical
  induction k generalizing P with
  | zero => rw [iteratedLiftAndProject_zero, bccOp_zero]; exact subset_convexHull ℝ P
  | succ k ih =>
    intro x hx; rw [mem_bccOp_iff]; intro S hS
    obtain ⟨i, hiS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS'_card : (S.erase i).card = k := by have := Finset.card_erase_of_mem hiS; omega
    rw [← Finset.insert_erase hiS, seqConvexHull_insert]
    rw [iteratedLiftAndProject_succ_eq_iInter hP k, Set.mem_iInter] at hx
    exact convexHull_mono (Set.union_subset_union (fun _ hz ↦ mem_bccOp_iff.mp (ih
      (Set.inter_subset_left.trans hP) hz) _ hS'_card) (fun _ hz ↦ mem_bccOp_iff.mp (ih
      (Set.inter_subset_left.trans hP) hz) _ hS'_card)) (hx i)
/-- After `Fintype.card n` rounds, `iteratedLiftAndProject` recovers `integerHull P` on `[0, 1]^n`.
-/
theorem iteratedLiftAndProject_card_eq_integerHull {n : Type*} [Fintype n] {P : Set (n → ℝ)} (hP :
  P ⊆ Convex.piBox 0 1) : iteratedLiftAndProject (Fintype.card n) P = integerHull P := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · have := Fintype.card_eq_zero_iff.mp h0
    rw [h0, iteratedLiftAndProject_zero, integerHull_def, Set.inter_eq_self_of_subset_left fun _ _
      ↦ mem_intPoints_iff.mpr fun i ↦ IsEmpty.elim ‹IsEmpty n› i]
    exact (Set.subsingleton_of_subsingleton (s := P)).convex.convexHull_eq.symm
  · exact Set.Subset.antisymm ((bccOp_card_eq_integerHull hP).symm ▸
      iteratedLiftAndProject_subset_bccOp _ hP) (integerHull_subset_iteratedLiftAndProject hP
      (Or.inl hpos))

/-! ### Sherali–Adams Hierarchy $SA^k(P)$, Extended Formulation, and Stable-Set Lower Bound -/
/-- Multilinearized RLT product $\sum_{T \subseteq U_2} (-1)^{|T|} y_{U_1 \cup T}$. -/
def rltProd {n : Type*} [DecidableEq n] (y : Finset n → ℝ) (U₁ U₂ : Finset n) : ℝ := ∑ T ∈
  U₂.powerset, (-1 : ℝ) ^ T.card * y (U₁ ∪ T)
/-- Linearized affine-row shift $S \mapsto (\sum_r a_r y_{\mathrm{insert}\, r\, S}) - \beta y_S$.
-/
def rowShift {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (β : ℝ) (y : Finset n → ℝ) :
  Finset n → ℝ := fun S ↦ (∑ r : n, a r * y (insert r S)) - β * y S
/-- Multilinearized RLT constraint for $(a \cdot x - \beta) \prod_{U_1} x_i \prod_{U_2} (1-x_j)$.
-/
def rltLinearize {n : Type*} [Fintype n] [DecidableEq n] (y : Finset n → ℝ) (a : n → ℝ) (β : ℝ) (U₁
  U₂ : Finset n) : ℝ := rltProd (rowShift a β y) U₁ U₂
/-- Level-`k` Sherali–Adams linear system feasibility on $P = \{x \in [0, 1]^n \mid A x \ge b\}$.
-/
def IsSheraliAdamsWitness {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) (b :
  m → ℝ) (y : Finset n → ℝ) : Prop := y ∅ = 1 ∧ (∀ U₁ U₂ : Finset n, Disjoint U₁ U₂ → (U₁ ∪
  U₂).card ≤ k + 1 → 0 ≤ rltProd y U₁ U₂) ∧ ∀ (ℓ : m) (U₁ U₂ : Finset n), Disjoint U₁ U₂ → (U₁ ∪
  U₂).card ≤ k → 0 ≤ rltLinearize y (A ℓ) (b ℓ) U₁ U₂
/-- Level-`k` Sherali–Adams relaxation $SA^k(P)$ of `cubePolytope A b`. -/
def sheraliAdams {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) (b : m → ℝ) :
    Set (n → ℝ) := {x | ∃ y : Finset n → ℝ, IsSheraliAdamsWitness k A b y ∧ ∀ i : n, x i = y {i}}
/-- Definitional equality for `sheraliAdams`. -/
lemma sheraliAdams_def {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) (b : m
  → ℝ) : sheraliAdams k A b =
      {x | ∃ y : Finset n → ℝ, IsSheraliAdamsWitness k A b y ∧ ∀ i : n, x i = y {i}} := rfl
/-- Membership in `sheraliAdams k A b`. -/
@[simp, grind =] lemma mem_sheraliAdams_iff {m n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} {A :
  Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} : x ∈ sheraliAdams k A b ↔ ∃ y : Finset n → ℝ,
  IsSheraliAdamsWitness k A b y ∧ ∀ i : n, x i = y {i} := Iff.rfl
/-- `sheraliAdams` is antitone in the hierarchy level `k`. -/
theorem sheraliAdams_antitone_level {m n : Type*} [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b
  : m → ℝ} {k k' : ℕ} (hle : k ≤ k') : sheraliAdams k' A b ⊆ sheraliAdams k A b := fun _ ⟨y, ⟨hy0,
  hyB, hyL⟩, hx⟩ ↦ ⟨y, ⟨hy0, fun U₁ U₂ hd hc ↦ hyB U₁ U₂ hd (hc.trans (Nat.add_le_add_right hle
  1)), fun ℓ U₁ U₂ hd hc ↦ hyL ℓ U₁ U₂ hd (hc.trans hle)⟩, hx⟩
private lemma rltProd_comb {n : Type*} [DecidableEq n] (u v : ℝ) (g₁ g₂ : Finset n → ℝ) (U₁ U₂ :
  Finset n) : rltProd (fun I ↦ u * g₁ I + v * g₂ I) U₁ U₂ = u * rltProd g₁ U₁ U₂ + v * rltProd g₂
  U₁ U₂ := by
  simp only [rltProd, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma rltProd_scale {n : Type*} [DecidableEq n] (c : ℝ) (g : Finset n → ℝ) (U₁ U₂ : Finset
  n) : rltProd (fun I ↦ c * g I) U₁ U₂ = c * rltProd g U₁ U₂ := by
  simp only [rltProd, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- `sheraliAdams k A b` is convex for every `k : ℕ`. -/
theorem convex_sheraliAdams {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) (b
  : m → ℝ) : Convex ℝ (sheraliAdams k A b) := by
  rintro x₁ ⟨y₁, hy₁, hx₁⟩ x₂ ⟨y₂, hy₂, hx₂⟩ u v hu hv huv
  refine ⟨fun I ↦ u * y₁ I + v * y₂ I, ⟨by dsimp; rw [hy₁.1, hy₂.1]; linarith,
    fun U₁ U₂ hd hc ↦ ?_, fun ℓ U₁ U₂ hd hc ↦ ?_⟩, fun i ↦ by simp [hx₁ i, hx₂ i]⟩
  · rw [rltProd_comb]; exact add_nonneg (mul_nonneg hu (hy₁.2.1 U₁ U₂ hd hc)) (mul_nonneg hv
      (hy₂.2.1 U₁ U₂ hd hc))
  · have hshift : rowShift (A ℓ) (b ℓ) (fun I ↦ u * y₁ I + v * y₂ I) = fun I ↦ u * rowShift (A ℓ)
      (b ℓ) y₁ I + v * rowShift (A ℓ) (b ℓ) y₂ I := funext fun S ↦ by
      simp only [rowShift]
      have hs : (∑ r : n, A ℓ r * (u * y₁ (insert r S) + v * y₂ (insert r S))) = u * (∑ r : n, A ℓ
        r * y₁ (insert r S)) + v * (∑ r : n, A ℓ r * y₂ (insert r S)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [rltLinearize, hshift, rltProd_comb]
    exact add_nonneg (mul_nonneg hu (hy₁.2.2 ℓ U₁ U₂ hd hc)) (mul_nonneg hv (hy₂.2.2 ℓ U₁ U₂ hd hc))
private lemma rltProd_monomial {n : Type*} [DecidableEq n] (x : n → ℝ) : ∀ (U₁ U₂ : Finset n),
  Disjoint U₁ U₂ → rltProd (fun I ↦ ∏ i ∈ I, x i) U₁ U₂ = (∏ i ∈ U₁, x i) * ∏ j ∈ U₂, (1 - x j) :=
  fun U₁ U₂ ↦ by
  induction U₂ using Finset.induction_on with
  | empty => intro _; simp [rltProd]
  | insert u S huS ih =>
    intro hdisj; have huU₁ : u ∉ U₁ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self u S)
    rw [rltProd, Finset.sum_powerset_insert huS]
    have hins : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (insert u T).card * ∏ i ∈ U₁ ∪ insert u T, x i) = -(x
      u * rltProd (fun I ↦ ∏ i ∈ I, x i) U₁ S) := by
      rw [rltProd, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT
        ↦ ?_
      have huT : u ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) huS
      rw [Finset.card_insert_of_notMem huT, pow_succ, Finset.union_insert,
        Finset.prod_insert (by simp [huU₁, huT])]; ring
    have hr0 : (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ U₁ ∪ T, x i) = rltProd (fun I ↦ ∏ i ∈
      I, x i) U₁ S := rfl
    rw [hr0, hins, ih (hdisj.mono_right (Finset.subset_insert u S)), Finset.prod_insert huS]; ring
/-- At level $0$, `sheraliAdams 0 A b = cubePolytope A b`. -/
@[simp] theorem sheraliAdams_zero_eq_cubePolytope {m n : Type*} [Fintype n] [DecidableEq n] (A :
  Matrix m n ℝ) (b : m → ℝ) : sheraliAdams 0 A b = cubePolytope A b := by
  refine Set.Subset.antisymm (fun x ⟨y, ⟨hy0, hyB, hyL⟩, hx⟩ ↦ ⟨mem_unitCube_iff.mpr fun i ↦ ⟨?_,
    ?_⟩, fun ℓ ↦ ?_⟩)
    (fun x ⟨hxBox, hAx⟩ ↦ ⟨fun I ↦ ∏ i ∈ I, x i, ⟨by simp, ?_, ?_⟩, fun i ↦ by simp⟩)
  · simpa [rltProd, hx i] using hyB {i} ∅ (by simp) (by simp)
  · have h1 := hyB ∅ {i} (by simp) (by simp)
    rw [rltProd, show ({i} : Finset n) = insert i ∅ from rfl, Finset.sum_powerset_insert
      (Finset.notMem_empty i)] at h1
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.empty_union, hy0, one_mul, Finset.insert_empty, Finset.card_singleton, pow_one, ← hx
      i] at h1; change x i ≤ 1; linarith
  · have hℓ := hyL ℓ ∅ ∅ (by simp) (by simp)
    simp only [rltLinearize, rltProd, rowShift, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, Finset.empty_union, Finset.insert_empty, ← hx, hy0, mul_one,
      one_mul] at hℓ; have hmul : (A *ᵥ x) ℓ = ∑ r : n, A ℓ r * x r := rfl; linarith
  · intro U₁ U₂ hd _; rw [rltProd_monomial x U₁ U₂ hd]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (mem_unitCube_iff.mp hxBox i).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (mem_unitCube_iff.mp hxBox j).2)
  · intro ℓ U₁ U₂ _ hc; obtain ⟨rfl, rfl⟩ : U₁ = ∅ ∧ U₂ = ∅ := by simpa [Nat.le_zero] using hc
    simp only [rltLinearize, rltProd, rowShift, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, Finset.empty_union, Finset.insert_empty, Finset.prod_singleton,
      Finset.prod_empty, mul_one, one_mul, sub_nonneg]; exact hAx ℓ
/-- For every `k : ℕ`, `integerHull (cubePolytope A b) ⊆ sheraliAdams k A b`. -/
theorem integerHull_subset_sheraliAdams {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) (A :
  Matrix m n ℝ) (b : m → ℝ) : integerHull (cubePolytope A b) ⊆ sheraliAdams k A b := by
  refine convexHull_min (fun x ⟨⟨hxBox, hAx⟩, hxInt⟩ ↦ ⟨fun I ↦ ∏ i ∈ I, x i,
    ⟨by simp, fun U₁ U₂ hd _ ↦ ?_, fun ℓ U₁ U₂ hd _ ↦ ?_⟩, fun i ↦ by simp⟩)
    (convex_sheraliAdams k A b)
  · rw [rltProd_monomial x U₁ U₂ hd]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (mem_unitCube_iff.mp hxBox i).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (mem_unitCube_iff.mp hxBox j).2)
  · have hidem (r : n) (S : Finset n) : ∏ s ∈ insert r S, x s = x r * ∏ s ∈ S, x s := by
      by_cases hr : r ∈ S
      · rw [Finset.insert_eq_of_mem hr]; rcases zero_or_one_of_mem_piBox_intPoints hxBox hxInt r
          with h0 | h1 <;> [rw [Finset.prod_eq_zero hr h0, h0, zero_mul]; rw [h1, one_mul]]
      · exact Finset.prod_insert hr
    have hshift : rowShift (A ℓ) (b ℓ) (fun I ↦ ∏ i ∈ I, x i) = fun S ↦ ((A *ᵥ x) ℓ - b ℓ) * ∏ s ∈
      S, x s := funext fun S ↦ by
      simp only [rowShift, hidem]
      have hs : (∑ r : n, A ℓ r * (x r * ∏ s ∈ S, x s)) = (A *ᵥ x) ℓ * ∏ s ∈ S, x s := by
        change _ = (∑ r : n, A ℓ r * x r) * _; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [rltLinearize, hshift, rltProd_scale, rltProd_monomial x U₁ U₂ hd]
    exact mul_nonneg (sub_nonneg.mpr (hAx ℓ)) (mul_nonneg (Finset.prod_nonneg fun i _ ↦
      (mem_unitCube_iff.mp hxBox i).1) (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr
      (mem_unitCube_iff.mp hxBox j).2))
private lemma rltProd_cond {n : Type*} [DecidableEq n] (i₀ : n) (g : Finset n → ℝ) (U₁ U₂ : Finset
  n) : (i₀ ∈ U₂ → rltProd (fun I ↦ g (insert i₀ I)) U₁ U₂ = 0) ∧ (i₀ ∉ U₂ → rltProd (fun I ↦ g
  (insert i₀ I)) U₁ U₂ = rltProd g (insert i₀ U₁) U₂) ∧ (i₀ ∈ U₁ → rltProd (fun I ↦ g I - g (insert
  i₀ I)) U₁ U₂ = 0) ∧ (i₀ ∉ U₁ → i₀ ∈ U₂ → rltProd (fun I ↦ g I - g (insert i₀ I)) U₁ U₂ = rltProd
  g U₁ U₂) ∧ (i₀ ∉ U₁ → i₀ ∉ U₂ → rltProd (fun I ↦ g I - g (insert i₀ I)) U₁ U₂ = rltProd g U₁
  (insert i₀ U₂)) := by
  have hcanc (hi₀ : i₀ ∈ U₂) : rltProd (fun I ↦ g (insert i₀ I)) U₁ U₂ = 0 := by
    rw [rltProd, ← Finset.insert_erase hi₀, Finset.sum_powerset_insert (Finset.notMem_erase i₀ U₂),
      ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hi₀T := Finset.notMem_mono (Finset.mem_powerset.mp hT) (Finset.notMem_erase i₀ U₂)
    rw [Finset.card_insert_of_notMem hi₀T, pow_succ,
      show insert i₀ (U₁ ∪ insert i₀ T) = insert i₀ (U₁ ∪ T) by ext; simp]; ring
  refine ⟨hcanc, fun _ ↦ Finset.sum_congr rfl fun T _ ↦ by rw [Finset.insert_union],
    fun hi₀U₁ ↦ Finset.sum_eq_zero fun T _ ↦ by
      dsimp; rw [Finset.insert_eq_of_mem (Finset.mem_union_left T hi₀U₁), sub_self, mul_zero],
    fun _ hi₀U₂ ↦ ?_, fun _ hi₀U₂ ↦ ?_⟩
  · have h := rltProd_comb 1 (-1) g (fun I ↦ g (insert i₀ I)) U₁ U₂
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, hcanc hi₀U₂, sub_zero] at h; exact h
  · rw [rltProd, rltProd, Finset.sum_powerset_insert hi₀U₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hT) hi₀U₂),
      pow_succ, Finset.union_insert]; ring
/-- Conditioning step $SA^{k+1}(P) \subseteq L(SA^k(P))$ of the Sherali–Adams hierarchy. -/
theorem sheraliAdams_succ_subset_liftAndProject {m n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
  (A : Matrix m n ℝ) (b : m → ℝ) : sheraliAdams (k + 1) A b ⊆ liftAndProject (sheraliAdams k A b)
  := by
  rintro x ⟨y, hy, hx⟩; rw [mem_liftAndProject_iff]; intro i₀
  have hx_box : x ∈ cubePolytope A b := sheraliAdams_zero_eq_cubePolytope A b ▸
    sheraliAdams_antitone_level (Nat.zero_le _) ⟨y, hy, hx⟩
  by_cases h0 : y {i₀} = 0
  · exact subset_convexHull ℝ _ (Or.inl ⟨sheraliAdams_antitone_level (Nat.le_succ k) ⟨y, hy, hx⟩,
      (hx i₀).trans h0⟩)
  by_cases h1 : y {i₀} = 1
  · exact subset_convexHull ℝ _ (Or.inr ⟨sheraliAdams_antitone_level (Nat.le_succ k) ⟨y, hy, hx⟩,
      (hx i₀).trans h1⟩)
  let lam : ℝ := y {i₀}
  have hlam_pos : 0 < lam := lt_of_le_of_ne
    (by dsimp [lam]; rw [← hx i₀]; exact (mem_unitCube_iff.mp hx_box.1 i₀).1) (Ne.symm h0)
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr
    (lt_of_le_of_ne (by dsimp [lam]; rw [← hx i₀]; exact (mem_unitCube_iff.mp hx_box.1 i₀).2) h1)
  let y1 : Finset n → ℝ := fun I ↦ lam⁻¹ * y (insert i₀ I)
  let y0 : Finset n → ℝ := fun I ↦ (1 - lam)⁻¹ * (y I - y (insert i₀ I))
  have hcond_nn (q : ℕ) (g : Finset n → ℝ) (hg : ∀ U₁ U₂ : Finset n, Disjoint U₁ U₂ → (U₁ ∪
    U₂).card ≤ q + 1 → 0 ≤ rltProd g U₁ U₂) (U₁ U₂ : Finset n) (hd : Disjoint U₁ U₂) (hc : (U₁ ∪
    U₂).card ≤ q) : 0 ≤ rltProd (fun I ↦ g (insert i₀ I)) U₁ U₂ ∧ 0 ≤ rltProd (fun I ↦ g I - g
    (insert i₀ I)) U₁ U₂ := by
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := rltProd_cond i₀ g U₁ U₂; refine ⟨?_, ?_⟩
    · by_cases h : i₀ ∈ U₂
      · exact (hc1 h).ge
      · rw [hc2 h]; refine hg (insert i₀ U₁) U₂ (Finset.disjoint_insert_left.mpr ⟨h, hd⟩) ?_
        rw [Finset.insert_union]; exact (Finset.card_insert_le i₀ _).trans (by omega)
    · by_cases hU₁ : i₀ ∈ U₁
      · exact (hc3 hU₁).ge
      · by_cases hU₂ : i₀ ∈ U₂
        · rw [hc4 hU₁ hU₂]; exact hg U₁ U₂ hd (hc.trans (Nat.le_succ _))
        · rw [hc5 hU₁ hU₂]; refine hg U₁ (insert i₀ U₂) (Finset.disjoint_insert_right.mpr ⟨hU₁, hd⟩)
            (by rw [Finset.union_insert]; exact (Finset.card_insert_le i₀ _).trans (by omega))
  have hshift1 (ℓ : m) : rowShift (A ℓ) (b ℓ) y1 = fun S ↦ lam⁻¹ * rowShift (A ℓ) (b ℓ) y (insert
    i₀ S) := funext fun S ↦ by
    simp only [rowShift, y1]
    have hs : (∑ r : n, A ℓ r * (lam⁻¹ * y (insert i₀ (insert r S)))) = lam⁻¹ * ∑ r : n, A ℓ r * y
      (insert r (insert i₀ S)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.insert_comm]; ring
    rw [hs]; ring
  have hshift0 (ℓ : m) : rowShift (A ℓ) (b ℓ) y0 = fun S ↦ (1 - lam)⁻¹ * (rowShift (A ℓ) (b ℓ) y S
    - rowShift (A ℓ) (b ℓ) y (insert i₀ S)) := funext fun S ↦ by
    simp only [rowShift, y0]
    have hs : (∑ r : n, A ℓ r * ((1 - lam)⁻¹ * (y (insert r S) - y (insert i₀ (insert r S))))) = (1
      - lam)⁻¹ * ((∑ r : n, A ℓ r * y (insert r S)) - ∑ r : n, A ℓ r * y (insert r (insert i₀ S)))
      := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.insert_comm]; ring
    rw [hs]; ring
  have hy1_wit : IsSheraliAdamsWitness k A b y1 := ⟨by simp [y1, lam, inv_mul_cancel₀
    hlam_pos.ne'], fun U₁ U₂ hd hc ↦ by
      change 0 ≤ rltProd (fun I ↦ lam⁻¹ * y (insert i₀ I)) U₁ U₂; rw [rltProd_scale]
      exact mul_nonneg (inv_nonneg.mpr hlam_pos.le) (hcond_nn (k + 1) y hy.2.1 U₁ U₂ hd hc).1,
    fun ℓ U₁ U₂ hd hc ↦ by
      rw [rltLinearize, hshift1 ℓ, rltProd_scale]; exact mul_nonneg (inv_nonneg.mpr hlam_pos.le)
        (hcond_nn k (rowShift (A ℓ) (b ℓ) y) (hy.2.2 ℓ) U₁ U₂ hd hc).1⟩
  have hy0_wit : IsSheraliAdamsWitness k A b y0 := ⟨by simp [y0, lam, hy.1, inv_mul_cancel₀
    h1lam_pos.ne'], fun U₁ U₂ hd hc ↦ by
      change 0 ≤ rltProd (fun I ↦ (1 - lam)⁻¹ * (y I - y (insert i₀ I))) U₁ U₂; rw [rltProd_scale]
      exact mul_nonneg (inv_nonneg.mpr h1lam_pos.le) (hcond_nn (k + 1) y hy.2.1 U₁ U₂ hd hc).2,
    fun ℓ U₁ U₂ hd hc ↦ by
      rw [rltLinearize, hshift0 ℓ, rltProd_scale]; exact mul_nonneg (inv_nonneg.mpr h1lam_pos.le)
        (hcond_nn k (rowShift (A ℓ) (b ℓ) y) (hy.2.2 ℓ) U₁ U₂ hd hc).2⟩
  have hx_comb : (1 - lam) • (fun r ↦ y0 {r}) + lam • (fun r ↦ y1 {r}) = x := funext fun r ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y0, y1, hx r]
    rw [mul_inv_cancel_left₀ h1lam_pos.ne', mul_inv_cancel_left₀ hlam_pos.ne']; ring
  rw [← hx_comb]; exact convex_convexHull ℝ _
    (subset_convexHull ℝ _ (Or.inl ⟨⟨y0, hy0_wit, fun _ ↦ rfl⟩, by simp [y0]⟩))
    (subset_convexHull ℝ _ (Or.inr ⟨⟨y1, hy1_wit, fun _ ↦ rfl⟩,
      by simp [y1, lam, inv_mul_cancel₀ hlam_pos.ne']⟩)) h1lam_pos.le hlam_pos.le (by ring)
/-- For every `k : ℕ`, $SA^k(P) \subseteq L^k(P)$ on $P = \text{cubePolytope } A\, b$. -/
theorem sheraliAdams_subset_iteratedLiftAndProject {m n : Type*} [Fintype n] [DecidableEq n] (k :
  ℕ) (A : Matrix m n ℝ) (b : m → ℝ) : sheraliAdams k A b ⊆ iteratedLiftAndProject k (cubePolytope A
  b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedLiftAndProject_succ]
    exact (sheraliAdams_succ_subset_liftAndProject k A b).trans (liftAndProject_mono ih)
/-- At level `Fintype.card n`, $SA^{|n|}(P) = P_I = L^{|n|}(P)$. -/
theorem sheraliAdams_card_eq_integerHull {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n
  ℝ) (b : m → ℝ) : sheraliAdams (Fintype.card n) A b = integerHull (cubePolytope A b) ∧
  sheraliAdams (Fintype.card n) A b = iteratedLiftAndProject (Fintype.card n) (cubePolytope A b) :=
  by
  have hLP := iteratedLiftAndProject_card_eq_integerHull (cubePolytope_subset_unitCube A b)
  have heq := Set.Subset.antisymm ((sheraliAdams_subset_iteratedLiftAndProject (Fintype.card n) A
    b).trans hLP.le) (integerHull_subset_sheraliAdams (Fintype.card n) A b)
  exact ⟨heq, heq.trans hLP.symm⟩
/-- **Relaxation hierarchy chain**: for $P = \text{cubePolytope } A\, b$ and `k ≤ Fintype.card n`,
$P_I \subseteq SA^k(P) \subseteq L^k(P) \subseteq B^k(P) \subseteq P$. -/
theorem sheraliAdams_relaxation_chain {m n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} (hk : k ≤
  Fintype.card n) (A : Matrix m n ℝ) (b : m → ℝ) : integerHull (cubePolytope A b) ⊆ sheraliAdams k
  A b ∧ sheraliAdams k A b ⊆ iteratedLiftAndProject k (cubePolytope A b) ∧ iteratedLiftAndProject k
  (cubePolytope A b) ⊆ bccOp k (cubePolytope A b) ∧ bccOp k (cubePolytope A b) ⊆ cubePolytope A b
  := ⟨integerHull_subset_sheraliAdams k A b, sheraliAdams_subset_iteratedLiftAndProject k A b,
  iteratedLiftAndProject_subset_bccOp k (cubePolytope_subset_unitCube A b), bccOp_subset_of_convex
  hk (convex_cubePolytope A b)⟩
private lemma filter_card_le_eq_biUnion {n : Type*} [Fintype n] [DecidableEq n] (q : ℕ) :
  (Finset.univ.filter fun S : Finset n ↦ S.card ≤ q) = (Finset.range (min q (Fintype.card n) +
  1)).biUnion (fun s ↦ (Finset.univ : Finset n).powersetCard s) := by
  ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
  refine ⟨fun hle ↦ ⟨S.card, by have := S.card_le_univ; omega, rfl⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
private lemma card_finset_le {n : Type*} [Fintype n] (q : ℕ) : Fintype.card {S : Finset n // S.card
  ≤ q} = ∑ s ∈ Finset.range (min q (Fintype.card n) + 1), (Fintype.card n).choose s := by
  classical
  rw [Fintype.card_subtype, filter_card_le_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.card_powersetCard, Finset.card_univ]
  · intro s₁ _ s₂ _ hne; exact Finset.disjoint_left.mpr fun S h1 h2 ↦ hne
      ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
private lemma card_disjoint_pair_le {n : Type*} [Fintype n] [DecidableEq n] (q : ℕ) : Fintype.card
  {uv : Finset n × Finset n // Disjoint uv.1 uv.2 ∧ (uv.1 ∪ uv.2).card ≤ q} = ∑ s ∈ Finset.range
  (min q (Fintype.card n) + 1), 2 ^ s * (Fintype.card n).choose s := by
  rw [Fintype.card_subtype]
  let slice (S : Finset n) : Finset (Finset n × Finset n) := S.powerset.image fun U₁ ↦ (U₁, S \ U₁)
  have hbij : (Finset.univ.filter fun uv : Finset n × Finset n ↦ Disjoint uv.1 uv.2 ∧ (uv.1 ∪
    uv.2).card ≤ q) = (Finset.univ.filter fun S : Finset n ↦ S.card ≤ q).biUnion slice := by
    ext ⟨U₁, U₂⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      slice, Finset.mem_image, Finset.mem_powerset, Prod.mk.injEq]
    refine ⟨fun ⟨hd, hc⟩ ↦ ⟨U₁ ∪ U₂, hc, U₁, Finset.subset_union_left, rfl,
      Finset.union_sdiff_cancel_left hd⟩, fun ⟨S, hSc, V₁, hV₁S, h1, h2⟩ ↦ ?_⟩
    subst h1; subst h2; exact ⟨Finset.disjoint_sdiff, by rwa [Finset.union_sdiff_of_subset hV₁S]⟩
  have hslice_disj : ∀ S₁ ∈ Finset.univ.filter (fun S : Finset n ↦ S.card ≤ q), ∀ S₂ ∈
    Finset.univ.filter (fun S : Finset n ↦ S.card ≤ q), S₁ ≠ S₂ → Disjoint (slice S₁) (slice S₂) :=
    fun S₁ _ S₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨U₁, U₂⟩ h1 h2 ↦ hne <| by
      obtain ⟨_, hV₁, rfl, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨W₁, hW₁, hUW⟩ := Finset.mem_image.mp h2; rcases Prod.mk.inj hUW with ⟨rfl, heq2⟩
      calc S₁ = W₁ ∪ (S₁ \ W₁) := (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hV₁)).symm
        _ = W₁ ∪ (S₂ \ W₁) := by rw [← heq2]
        _ = S₂ := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hW₁)
  have hslice_card (S : Finset n) : (slice S).card = 2 ^ S.card := by
    dsimp [slice]; rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Finset.card_powerset]
  rw [hbij, Finset.card_biUnion hslice_disj, Finset.sum_congr rfl fun S _ ↦ hslice_card S,
    filter_card_le_eq_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2 ^ s) fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2]]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro s₁ _ s₂ _ hne; exact Finset.disjoint_left.mpr fun S h1 h2 ↦ hne
      ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
private lemma sa_reindex_ef {R P_aux n : Type*} [Fintype R] [Fintype P_aux] [Fintype n] {r p : ℕ}
  (hr : Fintype.card R = r) (hp : Fintype.card P_aux = p) {A₀ : Matrix R n ℝ} {B₀ : Matrix R P_aux
  ℝ} {b₀ : R → ℝ} {Q : Set (n → ℝ)} (hEF : IsExtendedFormulation A₀ B₀ b₀ Q) : ∃ (A' : Matrix (Fin
  r) n ℝ) (B' : Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ), IsExtendedFormulation A' B' b' Q := by
  let er : R ≃ Fin r := (Fintype.equivFin R).trans (finCongr hr)
  let ep : P_aux ≃ Fin p := (Fintype.equivFin P_aux).trans (finCongr hp)
  refine ⟨Matrix.of fun i j ↦ A₀ (er.symm i) j, Matrix.of fun i q ↦ B₀ (er.symm i) (ep.symm q), b₀
    ∘ er.symm, ?_⟩
  rw [isExtendedFormulation_iff] at hEF ⊢; intro x; rw [← hEF x]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ ep, fun i ↦ ?_⟩, fun ⟨y₀, hy₀⟩ ↦ ⟨y₀ ∘ ep.symm, fun i ↦ ?_⟩⟩
  · have hi := hy (er i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply] at hi ⊢
    rwa [← ep.symm.sum_comp (fun q ↦ B₀ i q * y (ep q)), show (∑ q, B₀ i (ep.symm q) *
      y (ep (ep.symm q))) = ∑ q, B₀ i (ep.symm q) * y q from Finset.sum_congr rfl fun q _ ↦ by simp]
  · have hi := hy₀ (er.symm i); simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply] at hi ⊢
    rwa [ep.symm.sum_comp (fun q ↦ B₀ (er.symm i) q * y₀ q)]
/-- **Linear extended formulation size of $SA^k(P)$**: for $P = \text{cubePolytope } A\, b$ with
`m` linear inequalities in `n` variables, `sheraliAdams k A b` admits a linear extended formulation
with `p = ∑_{s=0}^{min(k+1, |n|)} |n|.choose s` auxiliary moment variables and explicit constraint
count `r = 2|n| + 2 + ∑_{s=0}^{min(k+1, |n|)} 2^s |n|.choose s + m ∑_{s=0}^{min(k, |n|)} 2^s
|n|.choose s`. -/
theorem sheraliAdams_exists_extendedFormulation {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (k
  : ℕ) (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ) : ∃ (p r : ℕ) (A' : Matrix (Fin r) n ℝ) (B' :
  Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ), IsExtendedFormulation A' B' b' (sheraliAdams k A b) ∧
  p = ∑ s ∈ Finset.range (min (k + 1) (Fintype.card n) + 1), (Fintype.card n).choose s ∧ r = 2 *
  Fintype.card n + 2 + (∑ s ∈ Finset.range (min (k + 1) (Fintype.card n) + 1), 2 ^ s *
  (Fintype.card n).choose s) + m * ∑ s ∈ Finset.range (min k (Fintype.card n) + 1), 2 ^ s *
  (Fintype.card n).choose s := by
  let P_aux := {S : Finset n // S.card ≤ k + 1}
  let DisjPair (q : ℕ) := {uv : Finset n × Finset n // Disjoint uv.1 uv.2 ∧ (uv.1 ∪ uv.2).card ≤ q}
  let R := (n × Bool) ⊕ Bool ⊕ DisjPair (k + 1) ⊕ (Fin m × DisjPair k)
  let extMomLin : (P_aux → ℝ) →ₗ[ℝ] (Finset n → ℝ) :=
    { toFun := fun z S ↦ if h : S.card ≤ k + 1 then z ⟨S, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun S ↦ by by_cases h : S.card ≤ k + 1 <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun S ↦ by by_cases h : S.card ≤ k + 1 <;> simp [h] }
  let rltProdLin (U₁ U₂ : Finset n) : (Finset n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ rltProd y U₁ U₂
      map_add' := fun y₁ y₂ ↦ by simpa [Pi.add_def] using rltProd_comb 1 1 y₁ y₂ U₁ U₂
      map_smul' := fun c y ↦ by simpa [Pi.smul_def] using rltProd_scale c y U₁ U₂ }
  let rowShiftLin (a : n → ℝ) (β : ℝ) : (Finset n → ℝ) →ₗ[ℝ] (Finset n → ℝ) :=
    { toFun := rowShift a β
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [rowShift, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c y ↦ funext fun S ↦ by
        simp only [rowShift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (∑ r : n, a r * (c * y (insert r S))) = c * ∑ r : n, a r * y (insert r S) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring }
  let rowB (row : R) : (P_aux → ℝ) →ₗ[ℝ] ℝ := match row with
    | Sum.inl (i, false) => -LinearMap.proj (⟨{i}, by simp⟩ : P_aux)
    | Sum.inl (i, true) => LinearMap.proj (⟨{i}, by simp⟩ : P_aux)
    | Sum.inr (Sum.inl false) => LinearMap.proj (⟨∅, by simp⟩ : P_aux)
    | Sum.inr (Sum.inl true) => -LinearMap.proj (⟨∅, by simp⟩ : P_aux)
    | Sum.inr (Sum.inr (Sum.inl uv)) => (rltProdLin uv.1.1 uv.1.2).comp extMomLin
    | Sum.inr (Sum.inr (Sum.inr (ℓ, uv))) =>
        (rltProdLin uv.1.1 uv.1.2).comp ((rowShiftLin (A ℓ) (b ℓ)).comp extMomLin)
  let A₀ : Matrix R n ℝ := fun row j ↦ match row with
    | Sum.inl (i, b) => if j = i then (if b then -1 else 1) else 0 | Sum.inr _ => 0
  let B₀ : Matrix R P_aux ℝ := fun row q ↦ rowB row (Pi.single q 1)
  let b₀ : R → ℝ := fun | Sum.inr (Sum.inl b) => if b then -1 else 1 | _ => 0
  have hB₀ (z : P_aux → ℝ) (row : R) : (B₀ *ᵥ z) row = rowB row z := by
    conv_rhs => rw [show z = ∑ q : P_aux, z q • Pi.single q 1 by ext; simp [Pi.single_apply]]
    rw [map_sum]; simp only [Matrix.mulVec, dotProduct, B₀, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hA₀_f (x : n → ℝ) (i : n) : (A₀ *ᵥ x) (Sum.inl (i, false)) = x i := by
    simp [A₀, Matrix.mulVec, dotProduct]
  have hA₀_t (x : n → ℝ) (i : n) : (A₀ *ᵥ x) (Sum.inl (i, true)) = -x i := by
    simp [A₀, Matrix.mulVec, dotProduct]
  have hA₀_r (x : n → ℝ) (s : Bool ⊕ DisjPair (k + 1) ⊕ (Fin m × DisjPair k)) :
      (A₀ *ᵥ x) (Sum.inr s) = 0 := by simp [A₀, Matrix.mulVec, dotProduct]
  have hp : Fintype.card P_aux = ∑ s ∈ Finset.range (min (k + 1) (Fintype.card n) + 1),
    (Fintype.card n).choose s := card_finset_le (k + 1)
  have hr : Fintype.card R = 2 * Fintype.card n + 2 + (∑ s ∈ Finset.range (min (k + 1)
    (Fintype.card n) + 1), 2 ^ s * (Fintype.card n).choose s) + m * ∑ s ∈ Finset.range (min k
    (Fintype.card n) + 1), 2 ^ s * (Fintype.card n).choose s := by
    dsimp only [R, DisjPair]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, card_disjoint_pair_le]; ring
  have hEF₀ : IsExtendedFormulation A₀ B₀ b₀ (sheraliAdams k A b) := by
    rw [isExtendedFormulation_iff]; intro x
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨extMomLin z, ⟨?_, fun U₁ U₂ hd hc ↦ ?_, fun ℓ U₁ U₂ hd hc ↦ ?_⟩,
      fun i ↦ ?_⟩, fun ⟨y, ⟨hy0, hyB, hyL⟩, hx⟩ ↦ ⟨fun S ↦ y S.1, fun row ↦ ?_⟩⟩
    · have h1 := hz (Sum.inr (Sum.inl false)); have h2 := hz (Sum.inr (Sum.inl true))
      rw [Pi.add_apply, hA₀_r, hB₀] at h1 h2; dsimp [b₀, rowB] at h1 h2
      simpa [extMomLin] using (by linarith : z ⟨∅, by simp⟩ = 1)
    · have h1 := hz (Sum.inr (Sum.inr (Sum.inl ⟨(U₁, U₂), hd, hc⟩)))
      rw [Pi.add_apply, hA₀_r, hB₀] at h1; simpa [b₀, rowB, rltProdLin] using h1
    · have h1 := hz (Sum.inr (Sum.inr (Sum.inr (ℓ, ⟨(U₁, U₂), hd, hc⟩))))
      rw [Pi.add_apply, hA₀_r, hB₀] at h1
      simpa [b₀, rowB, rltProdLin, rowShiftLin, rltLinearize] using h1
    · have h1 := hz (Sum.inl (i, false)); have h2 := hz (Sum.inl (i, true))
      rw [Pi.add_apply, hA₀_f, hB₀] at h1; rw [Pi.add_apply, hA₀_t, hB₀] at h2
      dsimp [b₀, rowB] at h1 h2; simpa [extMomLin] using (by linarith : x i = z ⟨{i}, by simp⟩)
    · rcases row with ⟨i, (_ | _)⟩ | (_ | _) | ⟨⟨U₁, U₂⟩, hd, hc⟩ | ⟨ℓ, ⟨U₁, U₂⟩, hd, hc⟩
      · rw [Pi.add_apply, hA₀_f, hB₀]; simp [b₀, rowB, hx i]
      · rw [Pi.add_apply, hA₀_t, hB₀]; simp [b₀, rowB, hx i]
      · rw [Pi.add_apply, hA₀_r, hB₀]; simp [b₀, rowB, hy0]
      · rw [Pi.add_apply, hA₀_r, hB₀]; simp [b₀, rowB, hy0]
      · rw [Pi.add_apply, hA₀_r, hB₀, zero_add]; dsimp [b₀, rowB, rltProdLin]
        rw [show rltProd (extMomLin fun S ↦ y S.1) U₁ U₂ = rltProd y U₁ U₂ from Finset.sum_congr rfl
          fun T hT ↦ by
            simp [extMomLin, (Finset.card_le_card (Finset.union_subset_union_right
              (Finset.mem_powerset.mp hT))).trans hc]]; exact hyB U₁ U₂ hd hc
      · rw [Pi.add_apply, hA₀_r, hB₀, zero_add]; dsimp [b₀, rowB, rltProdLin, rowShiftLin]
        rw [show rltProd (rowShift (A ℓ) (b ℓ) (extMomLin fun S ↦ y S.1)) U₁ U₂ = rltLinearize y
          (A ℓ) (b ℓ) U₁ U₂ from Finset.sum_congr rfl fun T hT ↦ by
            have hTc := (Finset.card_le_card (Finset.union_subset_union_right
              (Finset.mem_powerset.mp hT))).trans hc
            simp [rowShift, extMomLin, hTc.trans (Nat.le_succ k), fun r ↦
              (Finset.card_insert_le r (U₁ ∪ T)).trans (Nat.add_le_add_right hTc 1)]]
        exact hyL ℓ U₁ U₂ hd hc
  obtain ⟨A', B', b', hEF'⟩ := sa_reindex_ef rfl rfl hEF₀
  exact ⟨Fintype.card P_aux, Fintype.card R, A', B', b', hEF', hp, hr⟩
/-- Edge-inequality matrix for `edgeStableSetPolytope G`, imposing `-x u - x v ≥ -1` (`x u + x v ≤
1`) on every adjacent pair `G.Adj u v`. -/
def graphStableSetMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
  Matrix {uv : V × V // G.Adj uv.1 uv.2} V ℝ := fun uv w ↦ (if w = uv.1.1 then -1 else 0) + (if w =
  uv.1.2 then -1 else 0)
/-- Right-hand side vector `-1` for `graphStableSetMatrix G`. -/
def graphStableSetRhs {V : Type*} (G : SimpleGraph V) : {uv : V × V // G.Adj uv.1 uv.2} → ℝ :=
  fun _ ↦ -1
/-- `cubePolytope` of `graphStableSetMatrix G` and `graphStableSetRhs G` equals
`edgeStableSetPolytope G`. -/
@[simp] theorem cubePolytope_graphStableSetMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : cubePolytope (graphStableSetMatrix G) (graphStableSetRhs G) =
      edgeStableSetPolytope G := by
  ext x; simp only [mem_cubePolytope_iff, mem_edgeStableSetPolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v hadj ↦ ?_, fun h ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
  · have huv := h ⟨(u, v), hadj⟩; simp only [graphStableSetMatrix, graphStableSetRhs, Matrix.mulVec,
      dotProduct, add_mul, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at huv; linarith
  · have huv := h u v hadj; simp only [graphStableSetMatrix, graphStableSetRhs, Matrix.mulVec,
      dotProduct, add_mul, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith
private lemma rltProd_of_card_ge_two_eq_zero {V : Type*} [DecidableEq V] {g : Finset V → ℝ} (hg : ∀
  I : Finset V, 2 ≤ I.card → g I = 0) : (∀ U₁ U₂ : Finset V, 2 ≤ U₁.card → rltProd g U₁ U₂ = 0) ∧
  (∀ (w : V) (U₂ : Finset V), w ∉ U₂ → rltProd g {w} U₂ = g {w}) ∧ (∀ U₂ : Finset V, rltProd g ∅ U₂
  = g ∅ - ∑ w ∈ U₂, g {w}) := by
  have h2 (U₁ U₂ : Finset V) (hU₁ : 2 ≤ U₁.card) : rltProd g U₁ U₂ = 0 := Finset.sum_eq_zero fun
    T _ ↦ by rw [hg _ (hU₁.trans (Finset.card_le_card Finset.subset_union_left)), mul_zero]
  have h1 (w : V) (U₂ : Finset V) (hwU₂ : w ∉ U₂) : rltProd g {w} U₂ = g {w} := by
    rw [rltProd, Finset.sum_eq_single ∅] <;> [simp; skip; simp]
    intro T hT hT0; have hwT : w ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) hwU₂
    have hT1 : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
    rw [Finset.singleton_union, hg (insert w T) (by rw [Finset.card_insert_of_notMem hwT]; omega),
      mul_zero]
  refine ⟨h2, h1, fun U₂ ↦ ?_⟩; induction U₂ using Finset.induction_on with
  | empty => simp [rltProd]
  | insert u W huW ih =>
    rw [rltProd, Finset.sum_powerset_insert huW, Finset.sum_insert huW]
    have hr0 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ T.card * g (∅ ∪ T)) = rltProd g ∅ W := rfl
    have hr1 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ (insert u T).card * g (∅ ∪ insert u T)) = -rltProd g
      {u} W := by
      rw [rltProd, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hT) huW),
        pow_succ, Finset.empty_union, Finset.singleton_union]; ring
    rw [hr0, ih, hr1, h1 u W huW]; ring
/-- **Laurent pseudo-moment witness on `edgeStableSetPolytope G`**: for any simple graph `G`, any
`S : Finset V`, and any `k : ℕ`, `(fun v ↦ if v ∈ S then 1 / (k + 2) else 0)` lies in `sheraliAdams
k (graphStableSetMatrix G) (graphStableSetRhs G)`. -/
theorem indicator_div_mem_sheraliAdams_graphStableSetMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) : (fun v ↦ if v ∈ S then (1 : ℝ) / (k + 2) else 0) ∈
      sheraliAdams k (graphStableSetMatrix G) (graphStableSetRhs G) := by
  let α : ℝ := (1 : ℝ) / (k + 2); have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hα_mul : ((k : ℝ) + 2) * α = 1 := mul_one_div_cancel hk2_pos.ne'
  have hα_nn : 0 ≤ α := (by positivity); let x0 : V → ℝ := fun v ↦ if v ∈ S then α else 0
  have hx0_nn (v : V) : 0 ≤ x0 v := by dsimp [x0]; split_ifs <;> [exact hα_nn; exact le_rfl]
  have hx0_le (v : V) : x0 v ≤ α := by dsimp [x0]; split_ifs <;> [exact le_rfl; exact hα_nn]
  let y : Finset V → ℝ := fun I ↦ if I = ∅ then 1 else if I.card = 1 then ∑ v ∈ I, x0 v else 0
  have hy_empty : y ∅ = 1 := (by simp [y]); have hy_sing (w : V) : y {w} = x0 w := by simp [y]
  have hy_ge2 (I : Finset V) (hI : 2 ≤ I.card) : y I = 0 := by
    dsimp [y]; rw [ite_eq_right (by rintro rfl; simp at hI), ite_eq_right (by omega)]
  obtain ⟨hy_r2, hy_r1, hy_r0⟩ := rltProd_of_card_ge_two_eq_zero hy_ge2
  refine ⟨y, ⟨hy_empty, fun U₁ U₂ hd hc ↦ ?_, fun ⟨⟨u, v⟩, hadj⟩ U₁ U₂ hd hc ↦ ?_⟩,
    fun w ↦ (hy_sing w).symm⟩
  · rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c; rw [hy_r0 U₂, hy_empty]
        have hsum_le : ∑ w ∈ U₂, y {w} ≤ (U₂.card : ℝ) * α := by
          simpa [hy_sing] using Finset.sum_le_card_nsmul U₂ x0 α fun w _ ↦ hx0_le w
        have hcard_le : (U₂.card : ℝ) ≤ (k : ℝ) + 2 :=
          by exact_mod_cast (by simpa using hc.trans (Nat.le_succ (k + 1)) : U₂.card ≤ k + 2)
        linarith [mul_le_mul_of_nonneg_right hcard_le hα_nn]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hy_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hy_sing]
        exact hx0_nn w
    · exact (hy_r2 U₁ U₂ hge).ge
  · have huv : u ≠ v := G.ne_of_adj hadj
    let g := rowShift (graphStableSetMatrix G ⟨(u, v), hadj⟩) (graphStableSetRhs G ⟨(u, v), hadj⟩) y
    have hg_eq (I : Finset V) : g I = y I - y (insert u I) - y (insert v I) := by
      simp only [g, rowShift, graphStableSetMatrix, graphStableSetRhs, add_mul, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; ring
    have hg_ge2 (I : Finset V) (hI : 2 ≤ I.card) : g I = 0 := by
      rw [hg_eq, hy_ge2 I hI, hy_ge2 _ (hI.trans (Finset.card_le_card (Finset.subset_insert u I))),
        hy_ge2 _ (hI.trans (Finset.card_le_card (Finset.subset_insert v I)))]; ring
    have hg_sing (w : V) : g {w} = if w = u ∨ w = v then 0 else x0 w := by
      rw [hg_eq, hy_sing]; by_cases hwu : w = u
      · subst hwu; rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self w), hy_sing,
          hy_ge2 (insert v {w}) (by rw [Finset.card_pair huv.symm])]; simp
      · by_cases hwv : w = v
        · subst hwv; rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self w), hy_sing,
            hy_ge2 (insert u {w}) (by rw [Finset.card_pair huv])]; simp [hwu]
        · rw [hy_ge2 (insert u {w}) (by rw [Finset.card_pair (Ne.symm hwu)]),
            hy_ge2 (insert v {w}) (by rw [Finset.card_pair (Ne.symm hwv)])]; simp [hwu, hwv]
    obtain ⟨hg_r2, hg_r1, hg_r0⟩ := rltProd_of_card_ge_two_eq_zero hg_ge2
    change 0 ≤ rltProd g U₁ U₂; rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c
        rw [hg_r0 U₂, hg_eq ∅, Finset.insert_empty, Finset.insert_empty, hy_empty, hy_sing, hy_sing]
        have hgs_le (w : V) : g {w} ≤ α := by
          rw [hg_sing]; split_ifs <;> [exact hα_nn; exact hx0_le w]
        have hsum_le : ∑ w ∈ U₂, g {w} ≤ (U₂.card : ℝ) * α := by
          simpa using Finset.sum_le_card_nsmul U₂ (fun w ↦ g {w}) α fun w _ ↦ hgs_le w
        have hcard_le : (U₂.card : ℝ) + 2 ≤ (k : ℝ) + 2 :=
          by exact_mod_cast Nat.add_le_add_right (by simpa using hc : U₂.card ≤ k) 2
        linarith [mul_le_mul_of_nonneg_right hcard_le hα_nn, hx0_le u, hx0_le v]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hg_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hg_sing]
        split_ifs <;> [exact le_rfl; exact hx0_nn w]
    · exact (hg_r2 U₁ U₂ hge).ge
/-- On `⊤`, the constant vector `(1 / (k + 2)) • 1` belongs to `SA^k(P)` for every `k : ℕ`. -/
theorem const_div_mem_sheraliAdams_completeGraph {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
  (fun _ : V ↦ (1 : ℝ) / (k + 2)) ∈ sheraliAdams k (graphStableSetMatrix (⊤ : SimpleGraph V))
  (graphStableSetRhs (⊤ : SimpleGraph V)) := by
  simpa using indicator_div_mem_sheraliAdams_graphStableSetMatrix (⊤ : SimpleGraph V) Finset.univ k
/-- **Violation of the clique inequality on $SA^{|V|-3}(P)$ for `K_n` (`|V| ≥ 3`)**: there exists a
point in `sheraliAdams (Fintype.card V - 3)` on `⊤` with coordinate sum strictly exceeding `1`. -/
theorem completeGraph_sheraliAdams_not_sum_le_one {V : Type*} [Fintype V] [DecidableEq V] (hV : 3 ≤
  Fintype.card V) : ∃ x ∈ sheraliAdams (Fintype.card V - 3) (graphStableSetMatrix (⊤ : SimpleGraph
  V)) (graphStableSetRhs (⊤ : SimpleGraph V)), 1 < ∑ v : V, x v := by
  refine ⟨_, const_div_mem_sheraliAdams_completeGraph (Fintype.card V - 3), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [one_lt_div (by positivity)]; exact_mod_cast (by omega : (Fintype.card V - 3) + 2 < _)
/-- **Sherali–Adams lower bound on `edgeStableSetPolytope ⊤` (`|V| ≥ 3`)**: at level `|V| - 3`,
`sheraliAdams` strictly contains the integer hull of `edgeStableSetPolytope ⊤`. -/
theorem completeGraph_sheraliAdams_ne_integerHull {V : Type*} [Fintype V] [DecidableEq V] (hV : 3 ≤
  Fintype.card V) : sheraliAdams (Fintype.card V - 3) (graphStableSetMatrix (⊤ : SimpleGraph V))
  (graphStableSetRhs (⊤ : SimpleGraph V)) ≠ integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V))
  := fun heq ↦ by obtain ⟨_, hxSA, hgt⟩ := completeGraph_sheraliAdams_not_sum_le_one hV
                  linarith [integerHull_edgeStableSetPolytope_top_sum_le_one (heq ▸ hxSA)]
/-- **Boundary sharpness for `|V| ≤ 2`**: when `Fintype.card V ≤ 2`, `edgeStableSetPolytope ⊤`
already equals its integer hull. -/
theorem edgeStableSetPolytope_top_eq_integerHull_of_card_le_two {V : Type*} [Fintype V] (hV :
  Fintype.card V ≤ 2) : edgeStableSetPolytope (⊤ : SimpleGraph V) = integerHull
  (edgeStableSetPolytope (⊤ : SimpleGraph V)) := by
  classical
  refine Set.Subset.antisymm (fun x ⟨hxCube, hxAdj⟩ ↦ ?_) (integerHull_subset_of_convex
    (convex_edgeStableSetPolytope _))
  have hsum : ∑ v : V, x v ≤ 1 := by
    interval_cases hc : Fintype.card V
    · have := Fintype.card_eq_zero_iff.mp hc; simp
    · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hc
      rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ False.elim (hne (hv₀ v))) (by simp)]
      exact (mem_unitCube_iff.mp hxCube v₀).2
    · let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hc).symm
      rw [← e.sum_comp, Fin.sum_univ_two]; exact hxAdj (e 0) (e 1) (e.injective.ne (by decide))
  rw [integerHull_edgeStableSetPolytope_top]
  let w : Option V → ℝ := fun | none => 1 - ∑ v : V, x v | some v => x v
  let z : Option V → V → ℝ := fun | none => 0 | some v => Pi.single v 1
  have hw_nn (o : Option V) (_ : o ∈ (Finset.univ : Finset (Option V))) : 0 ≤ w o := by
    cases o <;> [exact sub_nonneg.mpr hsum; exact (mem_unitCube_iff.mp hxCube _).1]
  have hz_mem (o : Option V) (_ : o ∈ (Finset.univ : Finset (Option V))) : z o ∈ convexHull ℝ
    (insert (0 : V → ℝ) (Set.range fun v : V ↦ Pi.single v 1)) := by
    cases o <;> [exact subset_convexHull ℝ _ (Or.inl rfl); exact subset_convexHull ℝ _ (Or.inr ⟨_,
      rfl⟩)]
  have hcomb : ∑ o : Option V, w o • z o = x := by
    ext u; simp [Fintype.sum_option, w, z, Pi.single_apply]
  exact hcomb ▸ (convex_convexHull ℝ _).sum_mem hw_nn (by simp [Fintype.sum_option, w]) hz_mem
/-- Consequently, when `Fintype.card V ≤ 2`, `sheraliAdams k` equals `integerHull
(edgeStableSetPolytope ⊤)` at every level `k : ℕ`. -/
theorem completeGraph_sheraliAdams_eq_integerHull_of_card_le_two {V : Type*} [Fintype V]
  [DecidableEq V] (hV : Fintype.card V ≤ 2) (k : ℕ) : sheraliAdams k (graphStableSetMatrix (⊤ :
  SimpleGraph V)) (graphStableSetRhs (⊤ : SimpleGraph V)) = integerHull (edgeStableSetPolytope (⊤ :
  SimpleGraph V)) := Set.Subset.antisymm ((sheraliAdams_antitone_level (Nat.zero_le k)).trans_eq
    ((by simp : sheraliAdams 0 _ _ = edgeStableSetPolytope ⊤).trans
      (edgeStableSetPolytope_top_eq_integerHull_of_card_le_two hV)))
    (cubePolytope_graphStableSetMatrix (⊤ : SimpleGraph V) ▸ integerHull_subset_sheraliAdams k _ _)

end Papers.arxiv_2311_00185
