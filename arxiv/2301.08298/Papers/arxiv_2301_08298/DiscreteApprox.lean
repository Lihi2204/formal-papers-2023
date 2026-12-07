module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Reduction

/-!
# Discrete Vertex Approximations $A_k$, Approximating Measures $\mu_k$, and Cylinder Measure

This module formalizes the discrete vertex sets $A_k$, approximating probability measures $\mu_k$,
unique cylinder tip vertices, two-code representation, and exact union-of-cylinders $\mu^*$-measure
of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Discrete vertex sets $A_k$**:
   `sierpinskiApproxFinset`, `sierpinskiApproxSet` ($A_k = F^{k-1}(A_1)$),
   `sierpinskiApproxSet_subset_sierpinskiGasket`, `sierpinskiApproxSet_mono`,
   `sierpinskiApproxSet_eq_iUnion_wordMap`.
2. **Unique cylinder tip vertices**:
   `cylinderTip` ($\hat{x}(u) = f_{u_1 \dots u_{k-1}}(z_{u_k})$),
   `sierpinskiCylinder_inter_sierpinskiApproxSet_eq_singleton` ($S_u \cap A_k = \{\hat{x}(u)\}$),
   and `count_cylinderTip_eq_of_mem_approxSet` ($1$ code in $A_1$, $2$ codes in
   $A_k \setminus A_1$).
3. **Approximating measures $\mu_k$ and cylinder measure**:
   `sierpinskiApproxMeasure`, `isProbabilityMeasure_sierpinskiApproxMeasure`,
   `sierpinskiApproxMeasure_succ`, `sierpinskiApproxMeasure_eq_two_code`,
   and `sierpinskiMeasure_iUnion_cylinders_eq`.

## Main declarations

- `sierpinskiWordsFinset`, `mem_sierpinskiWordsFinset_iff`, `card_sierpinskiWordsFinset`.
- `sierpinskiApproxFinset`, `sierpinskiApproxSet`, `sierpinskiApproxSet_subset_sierpinskiGasket`,
  `sierpinskiApproxSet_mono`, `sierpinskiApproxSet_eq_iUnion_wordMap`.
- `cylinderTip`, `sierpinskiCylinder_inter_sierpinskiApproxSet_eq_singleton`,
  `count_cylinderTip_eq_of_mem_approxSet`.
- `sierpinskiApproxMeasure`, `isProbabilityMeasure_sierpinskiApproxMeasure`,
  `sierpinskiApproxMeasure_succ`, `sierpinskiApproxMeasure_singleton`,
  `sierpinskiApproxMeasure_eq_two_code`, `sierpinskiMeasure_iUnion_cylinders_eq`.

## Source correspondence

- Section 2.2: discrete vertex approximations
  $A_k$ and invariant-measure approximations $\mu_k$.
- Lemma 8: exact $\mu^*$-measure $3^{-k} \#(I)$ of a finite union of
  $k$-cylinders.

## Formalization Notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

/-! ### Finite Word Sets and Discrete Vertex Approximations $A_k$ -/

section DiscreteApproximations

lemma fin3_eq_local (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Finite set $M^k$ of words of length $k$ in the alphabet $\{0, 1, 2\}$. -/
@[expose]
noncomputable def sierpinskiWordsFinset (k : ℕ) : Finset (Word (Fin 3)) :=
  (Finset.univ : Finset (Fin k → Fin 3)).image List.ofFn

lemma mem_sierpinskiWordsFinset_iff {k : ℕ} {w : Word (Fin 3)} :
    w ∈ sierpinskiWordsFinset k ↔ w.length = k := by
  simp only [sierpinskiWordsFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro hw
    refine ⟨fun i ↦ w[i.1]'(hw ▸ i.2), ?_⟩
    apply List.ext_getElem (by simp [hw])
    intro i hi1 hi2
    simp

lemma card_sierpinskiWordsFinset (k : ℕ) :
    (sierpinskiWordsFinset k).card = 3 ^ k := by
  simp [sierpinskiWordsFinset, Finset.card_image_of_injective _ List.ofFn_injective]

@[simp] lemma sierpinskiWordsFinset_zero :
    sierpinskiWordsFinset 0 = {[]} := by
  ext w; simp [mem_sierpinskiWordsFinset_iff]

lemma sierpinskiWordsFinset_succ (k : ℕ) :
    sierpinskiWordsFinset (k + 1) =
      (Finset.univ : Finset (Fin 3)).biUnion fun a ↦
        (sierpinskiWordsFinset k).image (a :: ·) := by
  ext u; simp only [mem_sierpinskiWordsFinset_iff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · intro hu; cases u with
    | nil => simp at hu
    | cons a w => exact ⟨a, w, by simpa using hu, rfl⟩
  · rintro ⟨a, w, hw, rfl⟩; simp [hw]

/-- Finite vertex set $A_k$ at iteration $k \ge 1$: $A_1 = \{z_0, z_1, z_2\}$ and
$A_{k+1} = \bigcup_{i=0}^2 f_i(A_k)$ ($A_0 = \emptyset$). -/
@[expose]
noncomputable def sierpinskiApproxFinset : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => ∅
  | 1 => Finset.univ.image sierpinskiVertex
  | k + 2 =>
      (Finset.univ : Finset (Fin 3)).biUnion fun i ↦
        (sierpinskiApproxFinset (k + 1)).image (sierpinskiSim i)

/-- Set-valued discrete approximation $A_k = F^{k-1}(A_1) \subseteq S$. -/
@[expose]
noncomputable def sierpinskiApproxSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (sierpinskiApproxFinset k : Set (EuclideanSpace ℝ (Fin 2)))

lemma sierpinskiApproxSet_def (k : ℕ) :
    sierpinskiApproxSet k = (sierpinskiApproxFinset k : Set (EuclideanSpace ℝ (Fin 2))) := rfl

@[simp] theorem sierpinskiApproxSet_one :
    sierpinskiApproxSet 1 = Set.range sierpinskiVertex := by
  ext x; simp [sierpinskiApproxSet, sierpinskiApproxFinset]

theorem sierpinskiApproxSet_succ {k : ℕ} (hk : 1 ≤ k) :
    sierpinskiApproxSet (k + 1) = setHutchinsonOp sierpinskiSim (sierpinskiApproxSet k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  ext x
  simp only [sierpinskiApproxSet, sierpinskiApproxFinset, Finset.coe_biUnion, Finset.coe_univ,
    mem_univ, iUnion_true, Finset.coe_image, setHutchinsonOp_apply, mem_iUnion]

/-- Every discrete approximation set $A_k$ ($k \ge 1$) is contained in the Sierpinski gasket $S$.
-/
theorem sierpinskiApproxSet_subset_sierpinskiGasket {k : ℕ} (hk : 1 ≤ k) :
    sierpinskiApproxSet k ⊆ sierpinskiGasket := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    rw [sierpinskiApproxSet_one]
    rintro _ ⟨i, rfl⟩
    exact sierpinskiVertex_mem_sierpinskiGasket i
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := by omega
    rw [← Nat.add_assoc, sierpinskiApproxSet_succ h1, setHutchinsonOp_apply]
    exact iUnion_subset fun i ↦ (image_mono (ih h1)).trans
      (image_sierpinskiSim_sierpinskiGasket_subset i)

/-- Every discrete approximation set $A_k$ ($k \ge 1$) is nonempty. -/
theorem sierpinskiApproxSet_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (sierpinskiApproxSet k).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact ⟨sierpinskiVertex 0, by rw [sierpinskiApproxSet_one]; exact ⟨0, rfl⟩⟩
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := by omega
    obtain ⟨x, hx⟩ := ih h1
    refine ⟨sierpinskiSim 0 x, ?_⟩
    rw [← Nat.add_assoc, sierpinskiApproxSet_succ h1, setHutchinsonOp_apply]
    exact mem_iUnion.mpr ⟨0, x, hx, rfl⟩

/-- Monotonicity $A_1 \subseteq A_2 \subseteq \dots \subseteq A_k$ of the nested discrete vertex
approximations. -/
theorem sierpinskiApproxSet_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    sierpinskiApproxSet j ⊆ sierpinskiApproxSet k := by
  have hstep : ∀ m : ℕ, 1 ≤ m → sierpinskiApproxSet m ⊆ sierpinskiApproxSet (m + 1) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero =>
      rw [sierpinskiApproxSet_succ le_rfl, sierpinskiApproxSet_one, setHutchinsonOp_apply]
      rintro _ ⟨i, rfl⟩
      exact mem_iUnion.mpr ⟨i, sierpinskiVertex i, ⟨i, rfl⟩, sierpinskiSim_vertex_self i⟩
    | succ d ih =>
      have h1 : 1 ≤ 1 + d := by omega
      rw [← Nat.add_assoc]
      conv_rhs => rw [sierpinskiApproxSet_succ (by omega : 1 ≤ 1 + d + 1), setHutchinsonOp_apply]
      conv_lhs => rw [sierpinskiApproxSet_succ h1, setHutchinsonOp_apply]
      exact iUnion_mono fun i ↦ image_mono (ih h1)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (Nat.le_add_right j d)).trans (hstep (j + d) (by omega))

/-- Word-map characterization of $A_k$ ($k \ge 1$):
$A_k = \bigcup_{w \in M^{k-1}} f_w(\{z_0, z_1, z_2\})$. -/
theorem sierpinskiApproxSet_eq_iUnion_wordMap {k : ℕ} (hk : 1 ≤ k) :
    sierpinskiApproxSet k =
      ⋃ w ∈ sierpinskiWordsFinset (k - 1),
        wordMap sierpinskiSim w '' Set.range sierpinskiVertex := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    simp [sierpinskiApproxSet_one]
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := by omega
    rw [← Nat.add_assoc, sierpinskiApproxSet_succ h1, setHutchinsonOp_apply, ih h1]
    ext y; simp only [mem_iUnion, mem_image, mem_sierpinskiWordsFinset_iff]
    constructor
    · rintro ⟨i, _, ⟨w, hw, z, hz, rfl⟩, rfl⟩
      exact ⟨i :: w, by simp [hw], z, hz, by rw [wordMap_cons, Function.comp_apply]⟩
    · rintro ⟨u, hu, z, hz, rfl⟩
      cases u with
      | nil => simp at hu
      | cons i w =>
        refine ⟨i, wordMap sierpinskiSim w z, ⟨w, by simpa using hu, z, hz, rfl⟩, ?_⟩
        rw [wordMap_cons, Function.comp_apply]

/-- Canonical tip vertex $\hat{x}(u) = f_{u_1 \dots u_{k-1}}(z_{u_k})$ associated with a nonempty
word $u \in M^k$ ($k \ge 1$). -/
@[expose]
noncomputable def cylinderTip (u : Word (Fin 3)) (hu : u ≠ []) :
    EuclideanSpace ℝ (Fin 2) :=
  wordMap sierpinskiSim u.dropLast (sierpinskiVertex (u.getLast hu))

lemma cylinderTip_def (u : Word (Fin 3)) (hu : u ≠ []) :
    cylinderTip u hu =
      wordMap sierpinskiSim u.dropLast (sierpinskiVertex (u.getLast hu)) := rfl

lemma cylinderTip_mem_sierpinskiCylinder (u : Word (Fin 3)) (hu : u ≠ []) :
    cylinderTip u hu ∈ sierpinskiCylinder u := by
  have happ : u.dropLast ++ [u.getLast hu] = u := List.dropLast_append_getLast hu
  have hmem : cylinderTip u hu ∈ sierpinskiCylinder (u.dropLast ++ [u.getLast hu]) := by
    rw [sierpinskiCylinder_append, sierpinskiCylinder_singleton, cylinderTip]
    refine ⟨sierpinskiSim (u.getLast hu) (sierpinskiVertex (u.getLast hu)), ?_, ?_⟩
    · exact ⟨sierpinskiVertex (u.getLast hu), sierpinskiVertex_mem_sierpinskiGasket _, rfl⟩
    · rw [sierpinskiSim_vertex_self]
  rwa [happ] at hmem

lemma cylinderTip_mem_sierpinskiApproxSet {k : ℕ} (hk : 1 ≤ k) {u : Word (Fin 3)}
    (hu_mem : u ∈ sierpinskiWordsFinset k) :
    cylinderTip u (by
      intro h0; have := mem_sierpinskiWordsFinset_iff.mp hu_mem
      rw [h0] at this; simp at this; omega) ∈ sierpinskiApproxSet k := by
  have hne : u ≠ [] := by
    intro h0; have := mem_sierpinskiWordsFinset_iff.mp hu_mem; rw [h0] at this; simp at this; omega
  rw [sierpinskiApproxSet_eq_iUnion_wordMap hk]
  refine mem_iUnion₂.mpr ⟨u.dropLast, ?_, sierpinskiVertex (u.getLast hne), ⟨_, rfl⟩, rfl⟩
  rw [mem_sierpinskiWordsFinset_iff, List.length_dropLast, mem_sierpinskiWordsFinset_iff.mp hu_mem]

private lemma sierpinskiSim_vertex_eq_iff (a b i j : Fin 3) :
    sierpinskiSim a (sierpinskiVertex b) = sierpinskiSim i (sierpinskiVertex j) ↔
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · rcases fin3_eq_local a with rfl | rfl | rfl <;>
      rcases fin3_eq_local b with rfl | rfl | rfl <;>
      rcases fin3_eq_local i with rfl | rfl | rfl <;>
      rcases fin3_eq_local j with rfl | rfl | rfl <;>
      first
      | exact fun _ ↦ Or.inl ⟨rfl, rfl⟩
      | exact fun _ ↦ Or.inr ⟨rfl, rfl⟩
      | (intro h
         exfalso
         have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
         have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
         simp only [sierpinskiSim_def, sierpinskiVertex_def, sierpinskiShift_def,
           smul_euclideanVec2, euclideanVec2_add, euclideanVec2_apply_zero,
           euclideanVec2_apply_one, Fin.isValue] at hc0 hc1
         have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
         linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact sierpinskiSim_vertex_comm a b

private lemma wordMap_replicate_vertex_self (m : ℕ) (b : Fin 3) :
    wordMap sierpinskiSim (List.replicate m b) (sierpinskiVertex b) = sierpinskiVertex b := by
  induction m with
  | zero => simp [wordMap_nil]
  | succ m ih =>
    rw [List.replicate_succ, wordMap_cons, Function.comp_apply, ih, sierpinskiSim_vertex_self]

private lemma sierpinskiCylinder_inter_wordMap_vertex_subset :
    ∀ {k : ℕ} {u w : Word (Fin 3)} (_hu : u.length = k) (_hw : w.length = k - 1)
      {j : Fin 3} (hk : 1 ≤ k),
      wordMap sierpinskiSim w (sierpinskiVertex j) ∈ sierpinskiCylinder u →
        wordMap sierpinskiSim w (sierpinskiVertex j) =
          cylinderTip u (by intro h0; rw [h0] at _hu; simp at _hu; omega)
  | 0, _, _, _, _, _, hk, _ => by omega
  | 1, u, w, hu, hw, j, _, hmem => by
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases u' with
      | cons _ _ => simp at hu
      | nil =>
        cases w with
        | cons _ _ => simp at hw
        | nil =>
          rw [sierpinskiCylinder_singleton] at hmem
          rcases hmem with ⟨y, hyS, hyz⟩
          rw [wordMap_nil] at hyz
          by_cases haj : a = j
          · subst haj; simp [cylinderTip]
          · exfalso
            have hza_mem :
                sierpinskiVertex j ∈ sierpinskiCylinder [a] ∩ sierpinskiCylinder [j] := by
              refine ⟨⟨y, hyS, hyz⟩, ?_⟩
              rw [sierpinskiCylinder_singleton]
              exact ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j,
                sierpinskiSim_vertex_self j⟩
            rw [sierpinskiCylinder_inter_eq_singleton haj, mem_singleton_iff] at hza_mem
            have hsim_eq : sierpinskiSim a (sierpinskiVertex j) =
                sierpinskiSim j (sierpinskiVertex j) := by
              rw [← hza_mem, sierpinskiSim_vertex_self]
            rcases (sierpinskiSim_vertex_eq_iff a j j j).mp hsim_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact haj rfl
  | m + 2, u, w, hu, hw, j, _, hmem => by
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases w with
      | nil => simp at hw
      | cons b w' =>
        have hu' : u'.length = m + 1 := by simpa using hu
        have hw' : w'.length = m := by simpa using hw
        rw [wordMap_cons, Function.comp_apply, sierpinskiCylinder_cons] at hmem
        by_cases hab : a = b
        · subst hab
          rcases hmem with ⟨y, hy_cyl, hy_eq⟩
          have hy_pt := injective_sierpinskiSim a hy_eq
          subst hy_pt
          have ih := sierpinskiCylinder_inter_wordMap_vertex_subset hu' hw' (by omega) hy_cyl
          have hne_u : a :: u' ≠ [] := List.cons_ne_nil _ _
          have hne_u' : u' ≠ [] := by intro h0; rw [h0] at hu'; simp at hu'
          have hlast : (a :: u').getLast hne_u = u'.getLast hne_u' := List.getLast_cons hne_u'
          have hdrop : (a :: u').dropLast = a :: u'.dropLast := List.dropLast_cons_of_ne_nil hne_u'
          simp only [cylinderTip, hdrop, hlast, wordMap_cons, Function.comp_apply]
          exact congr_arg (sierpinskiSim a) ih
        · rcases hmem with ⟨y, hy_cyl, hy_eq⟩
          have hpt_inter : sierpinskiSim b (wordMap sierpinskiSim w' (sierpinskiVertex j)) ∈
              sierpinskiCylinder [a] ∩ sierpinskiCylinder [b] := by
            refine ⟨?_, ?_⟩
            · rw [sierpinskiCylinder_singleton]
              exact ⟨y, sierpinskiCylinder_subset_sierpinskiGasket u' hy_cyl, hy_eq⟩
            · rw [sierpinskiCylinder_singleton]
              refine ⟨wordMap sierpinskiSim w' (sierpinskiVertex j), ?_, rfl⟩
              exact sierpinskiApproxSet_subset_sierpinskiGasket (k := m + 1) (by omega)
                (by rw [sierpinskiApproxSet_eq_iUnion_wordMap (k := m + 1) (by omega)]
                    exact mem_iUnion₂.mpr ⟨w',
                      mem_sierpinskiWordsFinset_iff.mpr hw',
                      sierpinskiVertex j, ⟨j, rfl⟩, rfl⟩)
          rw [sierpinskiCylinder_inter_eq_singleton hab, mem_singleton_iff] at hpt_inter
          have hy_eq_vb : y = sierpinskiVertex b := by
            apply injective_sierpinskiSim a
            rw [hy_eq, hpt_inter]
          have hy_rep : wordMap sierpinskiSim (List.replicate m b) (sierpinskiVertex b) ∈
              sierpinskiCylinder u' := by
            rwa [wordMap_replicate_vertex_self, ← hy_eq_vb]
          have htip_u' := sierpinskiCylinder_inter_wordMap_vertex_subset hu'
            (show (List.replicate m b).length = m + 1 - 1 by simp) (j := b) (by omega) hy_rep
          rw [wordMap_replicate_vertex_self] at htip_u'
          have hne_u : a :: u' ≠ [] := List.cons_ne_nil _ _
          have hne_u' : u' ≠ [] := by intro h0; rw [h0] at hu'; simp at hu'
          have hlast : (a :: u').getLast hne_u = u'.getLast hne_u' := List.getLast_cons hne_u'
          have hdrop : (a :: u').dropLast = a :: u'.dropLast := List.dropLast_cons_of_ne_nil hne_u'
          simp only [cylinderTip, hdrop, hlast, wordMap_cons, Function.comp_apply] at htip_u' ⊢
          rw [hpt_inter, ← htip_u']

/-- Every $k$-cylinder $S_u$ ($k \ge 1$) intersects the discrete vertex set $A_k$ at the unique
tip vertex $\hat{x}(u) = f_{u_1 \dots u_{k-1}}(z_{u_k})$. -/
theorem sierpinskiCylinder_inter_sierpinskiApproxSet_eq_singleton {k : ℕ} (hk : 1 ≤ k)
    {u : Word (Fin 3)} (hu : u.length = k) :
    sierpinskiCylinder u ∩ sierpinskiApproxSet k =
      {cylinderTip u (by intro h0; rw [h0] at hu; simp at hu; omega)} := by
  have hne : u ≠ [] := by intro h0; rw [h0] at hu; simp at hu; omega
  ext y; simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy_cyl, hyA⟩
    rw [sierpinskiApproxSet_eq_iUnion_wordMap hk] at hyA
    rcases mem_iUnion₂.mp hyA with ⟨w, hw, _, ⟨j, rfl⟩, rfl⟩
    exact sierpinskiCylinder_inter_wordMap_vertex_subset hu
      (mem_sierpinskiWordsFinset_iff.mp hw) hk hy_cyl
  · rintro rfl
    exact ⟨cylinderTip_mem_sierpinskiCylinder u hne,
      cylinderTip_mem_sierpinskiApproxSet hk (mem_sierpinskiWordsFinset_iff.mpr hu)⟩

/-- Discrete approximating probability measure $\mu_k = \mathbf{M}^{k-1}(\mu_1)$
for $k \ge 1$ ($\mu_0 = 0$). -/
@[expose]
noncomputable def sierpinskiApproxMeasure : ℕ → Measure (EuclideanSpace ℝ (Fin 2))
  | 0 => 0
  | k + 1 =>
      ENNReal.ofReal ((1 / 3 : ℝ) ^ (k + 1)) •
        ∑ w ∈ sierpinskiWordsFinset k,
          ∑ j : Fin 3, Measure.dirac (wordMap sierpinskiSim w (sierpinskiVertex j))

lemma sierpinskiApproxMeasure_succ_def (k : ℕ) :
    sierpinskiApproxMeasure (k + 1) =
      ENNReal.ofReal ((1 / 3 : ℝ) ^ (k + 1)) •
        ∑ w ∈ sierpinskiWordsFinset k,
          ∑ j : Fin 3, Measure.dirac (wordMap sierpinskiSim w (sierpinskiVertex j)) := rfl

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Word-sum evaluation of $\mu_k(E)$ ($k \ge 1$) as $3^{-k}$ times the number of $k$-words $u$
whose tip vertex $\hat{x}(u)$ belongs to $E$. -/
theorem sierpinskiApproxMeasure_apply_set {k : ℕ} (hk : 1 ≤ k)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    sierpinskiApproxMeasure k E =
      ENNReal.ofReal ((1 / 3 : ℝ) ^ k) *
        ((@Finset.filter _ (fun u ↦
          if hu : u ≠ [] then cylinderTip u hu ∈ E else False)
          (Classical.decPred _) (sierpinskiWordsFinset k)).card : ℝ≥0∞) := by
  classical
  rw [Finset.filter_congr_decidable]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  simp only [sierpinskiApproxMeasure, smul_apply, smul_eq_mul]
  congr 1
  have hW_split : sierpinskiWordsFinset (m + 1) =
      (sierpinskiWordsFinset m).biUnion fun w ↦
        (Finset.univ : Finset (Fin 3)).image fun j ↦ w ++ [j] := by
    ext u; simp only [mem_sierpinskiWordsFinset_iff, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu
      have hne : u ≠ [] := by intro h0; rw [h0] at hu; simp at hu
      refine ⟨u.dropLast, ?_, u.getLast hne, List.dropLast_append_getLast hne⟩
      rw [List.length_dropLast, hu]; simp
    · rintro ⟨w, hw, j, rfl⟩
      simp [hw]
  have hdisj : ∀ w₁ ∈ sierpinskiWordsFinset m, ∀ w₂ ∈ sierpinskiWordsFinset m,
      w₁ ≠ w₂ → Disjoint ((Finset.univ : Finset (Fin 3)).image fun j ↦ w₁ ++ [j])
        ((Finset.univ : Finset (Fin 3)).image fun j ↦ w₂ ++ [j]) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, h_eq⟩
    have h_eq' : w₁ ++ [j₁] = w₂ ++ [j₂] := h_eq.symm
    have hdrop1 : (w₁ ++ [j₁]).dropLast = w₁ := by simp
    have hdrop2 : (w₂ ++ [j₂]).dropLast = w₂ := by simp
    exact hne (by rw [← hdrop1, h_eq', hdrop2])
  rw [hW_split, Finset.filter_biUnion,
    Finset.card_biUnion (fun w₁ hw₁ w₂ hw₂ hne ↦
      Finset.disjoint_filter_filter (hdisj w₁ hw₁ w₂ hw₂ hne)),
    measure_finset_sum_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [measure_finset_sum_apply, Finset.filter_image, Finset.card_image_of_injOn
    (fun j₁ _ j₂ _ h ↦ List.singleton_injective (List.append_cancel_left h)),
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htip : cylinderTip (w ++ [j]) (by simp) =
      wordMap sierpinskiSim w (sierpinskiVertex j) := by
    simp [cylinderTip]
  simp only [ne_eq, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
    not_false_eq_true, ↓reduceDIte, htip, Measure.dirac_apply]
  by_cases hmem : wordMap sierpinskiSim w (sierpinskiVertex j) ∈ E <;> simp [hmem]

/-- Every approximating measure $\mu_k$ ($k \ge 1$) is a probability measure. -/
theorem isProbabilityMeasure_sierpinskiApproxMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (sierpinskiApproxMeasure k) := by
  classical
  refine ⟨?_⟩
  rw [sierpinskiApproxMeasure_apply_set hk Set.univ]
  have hfilter :
      ((sierpinskiWordsFinset k).filter fun u ↦
        if hu : u ≠ [] then cylinderTip u hu ∈ (Set.univ : Set _) else False) =
      sierpinskiWordsFinset k :=
    Finset.filter_true_of_mem fun u huW ↦ by
      have hne : u ≠ [] := by
        intro h0; have := mem_sierpinskiWordsFinset_iff.mp huW; rw [h0] at this; simp at this; omega
      simp only [Set.mem_univ]
      split_ifs
  rw [Finset.filter_congr_decidable, hfilter, card_sierpinskiWordsFinset, Nat.cast_pow,
    Nat.cast_ofNat]
  have hprod : (1 / 3 : ℝ) ^ k * (3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h3 : (3 : ℝ≥0∞) ^ k = ENNReal.ofReal ((3 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h3, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 3) ^ k), hprod, ENNReal.ofReal_one]

private lemma measure_map_finset_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset ι) (μ : ι → Measure α) :
    Measure.map f (∑ i ∈ s, μ i) = ∑ i ∈ s, Measure.map f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- Iterated Markov operator recursion:
$\mu_{k+1} = \mathbf{M}(\mu_k) = \frac{1}{3} \sum_{i=0}^2 \mu_k \circ f_i^{-1}$ for $k \ge 1$. -/
theorem sierpinskiApproxMeasure_succ {k : ℕ} (hk : 1 ≤ k) :
    sierpinskiApproxMeasure (k + 1) = sierpinskiMarkovOp (sierpinskiApproxMeasure k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, sierpinskiMarkovOp_def]
  simp only [sierpinskiApproxMeasure]
  rw [sierpinskiWordsFinset_succ m, Finset.sum_biUnion]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmeas_i := (isContractingSimilarity_sierpinskiSim i).continuous.measurable
    have h13 : ENNReal.ofReal (1 / 3 : ℝ) = (1 / 3 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
    rw [Measure.map_smul]
    swap
    · exact hmeas_i.aemeasurable
    rw [measure_map_finset_sum hmeas_i,
      Finset.sum_image (fun w₁ _ w₂ _ h ↦ (List.cons.inj h).2)]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [smul_smul, pow_succ', ENNReal.ofReal_mul (by norm_num), measure_map_finset_sum hmeas_i]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Measure.map_dirac, wordMap_cons, Function.comp_apply, h13]
  · intro i _ i' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨w₂, _, h_eq⟩
    exact hne (List.cons.inj h_eq).1.symm

private lemma sierpinskiSim_vertex_mem_approxSet_one_iff (i j : Fin 3) :
    sierpinskiSim i (sierpinskiVertex j) ∈ sierpinskiApproxSet 1 ↔ i = j := by
  rw [sierpinskiApproxSet_one]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : sierpinskiSim m (sierpinskiVertex m) = sierpinskiSim i (sierpinskiVertex j) := by
      rw [sierpinskiSim_vertex_self]; exact hm
    rcases (sierpinskiSim_vertex_eq_iff m m i j).mp hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rintro rfl
    exact ⟨i, (sierpinskiSim_vertex_self i).symm⟩

/-- Multiplicity of tip-vertex codes in $M^k$ ($k \ge 2$): each original vertex $z_i \in A_1$ has
$1$ code, whereas each interior vertex $x \in A_k \setminus A_1$ has exactly $2$ codes. -/
lemma count_cylinderTip_eq_of_mem_approxSet :
    ∀ {k : ℕ} (_hk : 2 ≤ k) {x : EuclideanSpace ℝ (Fin 2)} (_hx : x ∈ sierpinskiApproxSet k),
      (@Finset.filter _ (fun u ↦
        if hu : u ≠ [] then cylinderTip u hu = x else False)
        (Classical.decPred _) (sierpinskiWordsFinset k)).card =
        @ite _ (x ∈ sierpinskiApproxSet 1) (Classical.propDecidable _) 1 2
  | 0, hk, _, _ => by omega
  | 1, hk, _, _ => by omega
  | 2, _, x, hx => by
    classical
    rw [Finset.filter_congr_decidable]
    have hx_cases : x ∈ sierpinskiApproxSet 2 := hx
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 2)] at hx_cases
    rcases mem_iUnion₂.mp hx_cases with ⟨w, hw, _, ⟨j, rfl⟩, rfl⟩
    have hw_len : w.length = 1 := mem_sierpinskiWordsFinset_iff.mp hw
    cases w with
    | nil => simp at hw_len
    | cons i w' =>
      cases w' with
      | cons _ _ => simp at hw_len
      | nil =>
        have hW2 : sierpinskiWordsFinset 2 =
            (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p ↦ [p.1, p.2] := by
          ext u; simp only [mem_sierpinskiWordsFinset_iff, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · intro hu; rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hu
            exact ⟨(a, b), rfl⟩
          · rintro ⟨⟨a, b⟩, rfl⟩; simp
        have hinj_pair :
            Function.Injective (fun p : Fin 3 × Fin 3 ↦ ([p.1, p.2] : Word (Fin 3))) := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          simp only [List.cons.injEq, and_true] at h
          exact Prod.ext h.1 h.2
        rw [hW2, Finset.filter_image, Finset.card_image_of_injOn (hinj_pair.injOn)]
        have hfilt_eq :
            ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦
              if hu : ([p.1, p.2] : Word (Fin 3)) ≠ [] then
                cylinderTip [p.1, p.2] hu =
                  wordMap sierpinskiSim [i] (sierpinskiVertex j) else False) =
            (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦
              (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, List.cons_ne_nil,
            not_false_eq_true, ↓reduceDIte, cylinderTip, List.dropLast_cons_of_ne_nil,
            List.dropLast_singleton, List.getLast_cons, List.getLast_singleton,
            wordMap_cons, wordMap_nil, Function.comp_apply, id_eq]
          exact sierpinskiSim_vertex_eq_iff p.1 p.2 i j
        rw [hfilt_eq]
        have hmem1_eq :
            wordMap sierpinskiSim [i] (sierpinskiVertex j) ∈ sierpinskiApproxSet 1 ↔ i = j := by
          simpa [wordMap_cons, wordMap_nil] using sierpinskiSim_vertex_mem_approxSet_one_iff i j
        by_cases hij : i = j
        · subst hij
          have hmem1 : wordMap sierpinskiSim [i] (sierpinskiVertex i) ∈ sierpinskiApproxSet 1 :=
            hmem1_eq.mpr rfl
          simp only [hmem1, ↓reduceIte]
          refine Finset.card_eq_one.mpr ⟨(i, i), ?_⟩
          ext ⟨a, b⟩; simp [Prod.mk.injEq]
        · have hnot1 : wordMap sierpinskiSim [i] (sierpinskiVertex j) ∉ sierpinskiApproxSet 1 :=
            fun h ↦ hij (hmem1_eq.mp h)
          simp only [hnot1, ↓reduceIte]
          have hpair :
              ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦
                (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i)) = {(i, j), (j, i)} := by
            ext ⟨a, b⟩; simp [Prod.mk.injEq]
          rw [hpair, Finset.card_pair (fun h ↦ hij (Prod.mk.inj h).1)]
  | m + 3, _, x, hx => by
    classical
    rw [Finset.filter_congr_decidable]
    have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ∀ b ∈ (Finset.univ : Finset (Fin 3)),
        a ≠ b → Disjoint ((sierpinskiWordsFinset (m + 2)).image (a :: ·))
          ((sierpinskiWordsFinset (m + 2)).image (b :: ·)) := by
      intro a _ b _ hab
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨w₂, _, heq⟩
      exact hab (List.cons.inj heq).1.symm
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun a ↦ ((bijective_sierpinskiSim a).2 x).choose
    have hy_spec : ∀ a, sierpinskiSim a (y a) = x :=
      fun a ↦ ((bijective_sierpinskiSim a).2 x).choose_spec
    have hcard_split :
        ((sierpinskiWordsFinset (m + 3)).filter fun u ↦
          if hu : u ≠ [] then cylinderTip u hu = x else False).card =
        ∑ a : Fin 3, ((sierpinskiWordsFinset (m + 2)).filter fun w ↦
          if hw : w ≠ [] then cylinderTip w hw = y a else False).card := by
      rw [sierpinskiWordsFinset_succ (m + 2), Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.filter_image,
          Finset.card_image_of_injOn (fun w₁ _ w₂ _ h ↦ (List.cons.inj h).2)]
        congr 1; ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hwW, htip⟩
          have hw_ne : w ≠ [] := by
            intro h0; have := mem_sierpinskiWordsFinset_iff.mp hwW; rw [h0] at this; simp at this
          rw [dite_eq_left_of_eq_true (eq_true (List.cons_ne_nil a w))] at htip
          refine ⟨hwW, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true hw_ne)]
          apply injective_sierpinskiSim a
          rw [hy_spec a, ← htip]
          have hdrop : (a :: w).dropLast = a :: w.dropLast := List.dropLast_cons_of_ne_nil hw_ne
          have hlast : (a :: w).getLast (List.cons_ne_nil a w) = w.getLast hw_ne :=
            List.getLast_cons hw_ne
          simp [cylinderTip, hdrop, hlast, wordMap_cons]
        · rintro ⟨hwW, htip⟩
          have hw_ne : w ≠ [] := by
            intro h0; have := mem_sierpinskiWordsFinset_iff.mp hwW; rw [h0] at this; simp at this
          rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at htip
          refine ⟨hwW, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true (List.cons_ne_nil a w))]
          have hdrop : (a :: w).dropLast = a :: w.dropLast := List.dropLast_cons_of_ne_nil hw_ne
          have hlast : (a :: w).getLast (List.cons_ne_nil a w) = w.getLast hw_ne :=
            List.getLast_cons hw_ne
          simp only [cylinderTip, hdrop, hlast, wordMap_cons, Function.comp_apply] at htip ⊢
          rw [htip, hy_spec a]
      · intro a ha b hb hab
        exact Finset.disjoint_filter_filter (hdisj a ha b hb hab)
    have hterm_eval : ∀ a : Fin 3,
        ((sierpinskiWordsFinset (m + 2)).filter fun w ↦
          if hw : w ≠ [] then cylinderTip w hw = y a else False).card =
        if y a ∈ sierpinskiApproxSet (m + 2) then
          (if y a ∈ sierpinskiApproxSet 1 then 1 else 2)
        else 0 := by
      intro a
      by_cases hyA : y a ∈ sierpinskiApproxSet (m + 2)
      · simp only [hyA, ↓reduceIte]
        have hih := count_cylinderTip_eq_of_mem_approxSet (by omega : 2 ≤ m + 2) hyA
        rw [Finset.filter_congr_decidable] at hih
        exact hih
      · simp only [hyA, ↓reduceIte]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hwW ↦ ?_)
        have hw_ne : w ≠ [] := by
          intro h0; have := mem_sierpinskiWordsFinset_iff.mp hwW; rw [h0] at this; simp at this
        rw [dite_eq_left_of_eq_true (eq_true hw_ne)]
        intro heq
        exact hyA (heq ▸ cylinderTip_mem_sierpinskiApproxSet (by omega : 1 ≤ m + 2) hwW)
    have hinter_tip : ∀ {a b : Fin 3}, a ≠ b →
        y a ∈ sierpinskiApproxSet (m + 2) → y b ∈ sierpinskiApproxSet (m + 2) →
        y a = sierpinskiVertex b ∧ y b = sierpinskiVertex a := by
      intro a b hab hya hyb
      have hxaS : y a ∈ sierpinskiGasket :=
        sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ m + 2) hya
      have hxbS : y b ∈ sierpinskiGasket :=
        sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ m + 2) hyb
      have hx_ab : x ∈ sierpinskiCylinder [a] ∩ sierpinskiCylinder [b] := by
        rw [sierpinskiCylinder_singleton, sierpinskiCylinder_singleton]
        exact ⟨⟨y a, hxaS, hy_spec a⟩, ⟨y b, hxbS, hy_spec b⟩⟩
      rw [sierpinskiCylinder_inter_eq_singleton hab, mem_singleton_iff] at hx_ab
      have h1 : y a = sierpinskiVertex b := injective_sierpinskiSim a ((hy_spec a).trans hx_ab)
      have h2 : y b = sierpinskiVertex a :=
        injective_sierpinskiSim b ((hy_spec b).trans (hx_ab.trans (sierpinskiSim_vertex_comm a b)))
      exact ⟨h1, h2⟩
    have hex_y : ∃ a₀ : Fin 3, y a₀ ∈ sierpinskiApproxSet (m + 2) := by
      have hx' := hx
      rw [sierpinskiApproxSet_succ (by omega : 1 ≤ m + 2), setHutchinsonOp_apply] at hx'
      rcases mem_iUnion.mp hx' with ⟨a₀, z, hz, rfl⟩
      have hzeq : y a₀ = z := injective_sierpinskiSim a₀ (hy_spec a₀)
      exact ⟨a₀, hzeq ▸ hz⟩
    rw [hcard_split, Fin.sum_univ_three, hterm_eval 0, hterm_eval 1, hterm_eval 2]
    by_cases hx1 : x ∈ sierpinskiApproxSet 1
    · simp only [hx1, ↓reduceIte]
      rw [sierpinskiApproxSet_one] at hx1
      rcases hx1 with ⟨i, rfl⟩
      have hyi_eq : y i = sierpinskiVertex i :=
        injective_sierpinskiSim i ((hy_spec i).trans (sierpinskiSim_vertex_self i).symm)
      have hyi1 : y i ∈ sierpinskiApproxSet 1 := by
        rw [sierpinskiApproxSet_one, hyi_eq]; exact ⟨i, rfl⟩
      have hyiA : y i ∈ sierpinskiApproxSet (m + 2) :=
        sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ m + 2) hyi1
      have hnot_other : ∀ a : Fin 3, a ≠ i → y a ∉ sierpinskiApproxSet (m + 2) := by
        intro a hai hya
        obtain ⟨_, hyi_v⟩ := hinter_tip hai hya hyiA
        rw [hyi_eq] at hyi_v
        exact hai (injective_sierpinskiVertex hyi_v.symm)
      rcases fin3_eq_local i with rfl | rfl | rfl
      · simp only [hyiA, hyi1, hnot_other 1 (by decide), hnot_other 2 (by decide),
          ↓reduceIte, add_zero]
      · simp only [hyiA, hyi1, hnot_other 0 (by decide), hnot_other 2 (by decide),
          ↓reduceIte, zero_add, add_zero]
      · simp only [hyiA, hyi1, hnot_other 0 (by decide), hnot_other 1 (by decide),
          ↓reduceIte, zero_add]
    · simp only [hx1, ↓reduceIte]
      rcases hex_y with ⟨a₀, hya₀⟩
      by_cases hya₀1 : y a₀ ∈ sierpinskiApproxSet 1
      · have hya₀1' := hya₀1
        rw [sierpinskiApproxSet_one] at hya₀1'
        rcases hya₀1' with ⟨b₀, hyb₀_eq⟩
        have hab₀ : a₀ ≠ b₀ := by
          intro heq; subst heq
          apply hx1; rw [sierpinskiApproxSet_one]
          refine ⟨a₀, ?_⟩
          rw [← hy_spec a₀, ← hyb₀_eq, sierpinskiSim_vertex_self]
        have hyb₀_val : y b₀ = sierpinskiVertex a₀ := by
          apply injective_sierpinskiSim b₀
          rw [hy_spec b₀, ← hy_spec a₀, ← hyb₀_eq, sierpinskiSim_vertex_comm]
        have hyb₀1 : y b₀ ∈ sierpinskiApproxSet 1 := by
          rw [sierpinskiApproxSet_one, hyb₀_val]; exact ⟨a₀, rfl⟩
        have hyb₀A : y b₀ ∈ sierpinskiApproxSet (m + 2) :=
          sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ m + 2) hyb₀1
        have hnot_third : ∀ c : Fin 3, c ≠ a₀ → c ≠ b₀ → y c ∉ sierpinskiApproxSet (m + 2) := by
          intro c hca hcb hyc
          obtain ⟨hya₀_c, _⟩ := hinter_tip hca.symm hya₀ hyc
          rw [← hyb₀_eq] at hya₀_c
          exact hcb (injective_sierpinskiVertex hya₀_c.symm)
        rcases fin3_eq_local a₀ with rfl | rfl | rfl <;>
          rcases fin3_eq_local b₀ with rfl | rfl | rfl
        · exact absurd rfl hab₀
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 2 (by decide) (by decide),
            ↓reduceIte, add_zero]
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 1 (by decide) (by decide),
            ↓reduceIte, add_zero]
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 2 (by decide) (by decide),
            ↓reduceIte, add_zero]
        · exact absurd rfl hab₀
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 0 (by decide) (by decide),
            ↓reduceIte, zero_add]
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 1 (by decide) (by decide),
            ↓reduceIte, add_zero]
        · simp only [hya₀, hya₀1, hyb₀A, hyb₀1, hnot_third 0 (by decide) (by decide),
            ↓reduceIte, zero_add]
        · exact absurd rfl hab₀
      · have hnot_other : ∀ a : Fin 3, a ≠ a₀ → y a ∉ sierpinskiApproxSet (m + 2) := by
          intro a haa₀ hya
          obtain ⟨hya₀_v, _⟩ := hinter_tip haa₀.symm hya₀ hya
          apply hya₀1; rw [sierpinskiApproxSet_one]; exact ⟨a, hya₀_v.symm⟩
        rcases fin3_eq_local a₀ with rfl | rfl | rfl
        · simp only [hya₀, hya₀1, hnot_other 1 (by decide), hnot_other 2 (by decide),
            ↓reduceIte, add_zero]
        · simp only [hya₀, hya₀1, hnot_other 0 (by decide), hnot_other 2 (by decide),
            ↓reduceIte, zero_add, add_zero]
        · simp only [hya₀, hya₀1, hnot_other 0 (by decide), hnot_other 1 (by decide),
            ↓reduceIte, zero_add]

/-- Singleton $\mu_k$-mass formula for $k \ge 2$. -/
theorem sierpinskiApproxMeasure_singleton {k : ℕ} (hk : 2 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiApproxMeasure k {x} =
      @ite _ (x ∈ sierpinskiApproxSet 1) (Classical.propDecidable _)
        (ENNReal.ofReal ((1 / 3 : ℝ) ^ k))
        (@ite _ (x ∈ sierpinskiApproxSet k) (Classical.propDecidable _)
          (ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ k)) 0) := by
  classical
  rw [sierpinskiApproxMeasure_apply_set (by omega : 1 ≤ k) {x}, Finset.filter_congr_decidable]
  simp only [mem_singleton_iff]
  by_cases hx1 : x ∈ sierpinskiApproxSet 1
  · have hxk : x ∈ sierpinskiApproxSet k :=
      sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ k) hx1
    have hcnt := count_cylinderTip_eq_of_mem_approxSet hk hxk
    rw [Finset.filter_congr_decidable] at hcnt
    simp only [hx1, ↓reduceIte, hcnt, Nat.cast_one, mul_one]
  · simp only [hx1, ↓reduceIte]
    by_cases hxk : x ∈ sierpinskiApproxSet k
    · have hcnt := count_cylinderTip_eq_of_mem_approxSet hk hxk
      rw [Finset.filter_congr_decidable] at hcnt
      simp only [hx1, hxk, ↓reduceIte, hcnt,
        Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, mul_comm]
    · simp only [hxk, ↓reduceIte]
      have hemp : ((sierpinskiWordsFinset k).filter fun u ↦
          if hu : u ≠ [] then cylinderTip u hu = x else False) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun u huW ↦ ?_
        have hw_ne : u ≠ [] := by
          intro h0
          have := mem_sierpinskiWordsFinset_iff.mp huW
          rw [h0] at this; simp at this; omega
        rw [dite_eq_left_of_eq_true (eq_true hw_ne)]
        intro heq
        exact hxk (heq ▸ cylinderTip_mem_sierpinskiApproxSet (by omega : 1 ≤ k) huW)
      rw [hemp]
      simp

/-- Two-code representation of $\mu_k$ for $k \ge 2$:
$\mu_k = 3^{-k} \sum_{i=0}^2 \delta_{z_i} + 2 \cdot 3^{-k} \sum_{x \in A_k \setminus A_1} \delta_x$.
-/
theorem sierpinskiApproxMeasure_eq_two_code {k : ℕ} (hk : 2 ≤ k) :
    sierpinskiApproxMeasure k =
      ENNReal.ofReal ((1 / 3 : ℝ) ^ k) • (∑ i : Fin 3, Measure.dirac (sierpinskiVertex i)) +
      ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ k) •
        (∑ x ∈ sierpinskiApproxFinset k \ sierpinskiApproxFinset 1, Measure.dirac x) := by
  classical
  refine Measure.ext fun E hE ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [sierpinskiApproxMeasure_apply_set (by omega : 1 ≤ k) E, Finset.filter_congr_decidable]
  let W_E := (sierpinskiWordsFinset k).filter fun u ↦
    if hu : u ≠ [] then cylinderTip u hu ∈ E else False
  let tip : Word (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ if hu : u ≠ [] then cylinderTip u hu else sierpinskiVertex 0
  have hmaps : Set.MapsTo tip (W_E : Set (Word (Fin 3)))
      (sierpinskiApproxFinset k : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    have hw_ne : u ≠ [] := by
      intro h0
      have := mem_sierpinskiWordsFinset_iff.mp hu.1
      rw [h0] at this; simp at this; omega
    simp only [tip, dite_eq_left_of_eq_true (eq_true hw_ne)]
    exact cylinderTip_mem_sierpinskiApproxSet (by omega : 1 ≤ k) hu.1
  have hcard_fib :=
    Finset.card_eq_sum_card_fiberwise (f := tip) (t := sierpinskiApproxFinset k) hmaps
  have hsplit_sum :
      ∑ x ∈ sierpinskiApproxFinset k, (W_E.filter fun u ↦ tip u = x).card =
        (∑ x ∈ sierpinskiApproxFinset 1, (W_E.filter fun u ↦ tip u = x).card) +
        (∑ x ∈ sierpinskiApproxFinset k \ sierpinskiApproxFinset 1,
          (W_E.filter fun u ↦ tip u = x).card) := by
    have hsub1 : sierpinskiApproxFinset 1 ⊆ sierpinskiApproxFinset k :=
      Finset.coe_subset.mp (sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ k))
    exact (Finset.sum_sdiff hsub1).symm.trans (add_comm _ _)
  have hterm_fib : ∀ x ∈ sierpinskiApproxFinset k,
      (W_E.filter fun u ↦ tip u = x).card =
        if x ∈ E then (if x ∈ sierpinskiApproxSet 1 then 1 else 2) else 0 := by
    intro x hxA
    have hxA' : x ∈ sierpinskiApproxSet k := hxA
    by_cases hxE : x ∈ E
    · simp only [hxE, ↓reduceIte]
      rw [← count_cylinderTip_eq_of_mem_approxSet hk hxA']
      congr 1; ext u
      simp only [W_E, tip, Finset.mem_filter]
      constructor
      · rintro ⟨⟨huW, _⟩, htip⟩
        have hw_ne : u ≠ [] := by
          intro h0
          have := mem_sierpinskiWordsFinset_iff.mp huW
          rw [h0] at this; simp at this; omega
        rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at htip ⊢
        exact ⟨huW, htip⟩
      · rintro ⟨huW, htip⟩
        have hw_ne : u ≠ [] := by
          intro h0
          have := mem_sierpinskiWordsFinset_iff.mp huW
          rw [h0] at this; simp at this; omega
        rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at htip
        refine ⟨⟨huW, ?_⟩, ?_⟩ <;> simp [hw_ne, htip, hxE]
    · simp only [hxE, ↓reduceIte]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u huW ↦ ?_)
      simp only [W_E, tip, Finset.mem_filter] at huW ⊢
      have hw_ne : u ≠ [] := by
        intro h0
        have := mem_sierpinskiWordsFinset_iff.mp huW.1
        rw [h0] at this; simp at this; omega
      rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at huW ⊢
      rintro rfl
      exact hxE huW.2
  have hsum1 :
      (∑ x ∈ sierpinskiApproxFinset 1, (W_E.filter fun u ↦ tip u = x).card) =
        ∑ i : Fin 3, if sierpinskiVertex i ∈ E then 1 else 0 := by
    have hA1 : sierpinskiApproxFinset 1 = Finset.univ.image sierpinskiVertex := rfl
    rw [hA1, Finset.sum_image (fun i _ j _ h ↦ injective_sierpinskiVertex h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiA : sierpinskiVertex i ∈ sierpinskiApproxFinset k :=
      sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ k)
        (by rw [sierpinskiApproxSet_one]; exact ⟨i, rfl⟩)
    rw [hterm_fib _ hiA]
    have hi1 : sierpinskiVertex i ∈ sierpinskiApproxSet 1 := by
      rw [sierpinskiApproxSet_one]; exact ⟨i, rfl⟩
    simp only [hi1, ↓reduceIte]
  have hsum2 :
      (∑ x ∈ sierpinskiApproxFinset k \ sierpinskiApproxFinset 1,
        (W_E.filter fun u ↦ tip u = x).card) =
        2 * ∑ x ∈ sierpinskiApproxFinset k \ sierpinskiApproxFinset 1, if x ∈ E then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_sdiff] at hx
    rw [hterm_fib x hx.1]
    have hx1 : x ∉ sierpinskiApproxSet 1 := hx.2
    simp only [hx1, ↓reduceIte]
    split_ifs <;> rfl
  rw [hcard_fib, hsplit_sum, hsum1, hsum2, Nat.cast_add, Nat.cast_mul, mul_add,
    measure_finset_sum_apply, measure_finset_sum_apply]
  congr 1
  · rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ hE]
    split_ifs with h <;> simp [h]
  · have hcoef : ENNReal.ofReal ((1 / 3 : ℝ) ^ k) * (2 : ℕ) =
        ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ k) := by
      rw [Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, mul_comm]
    rw [← mul_assoc, hcoef, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.dirac_apply' _ hE]
    split_ifs with h <;> simp [h]

/-- $\mu_k$ is supported on $A_k$: $\mu_k(E \cap A_k) = \mu_k(E)$ for every $k \ge 1$. -/
theorem sierpinskiApproxMeasure_inter_approxSet {k : ℕ} (hk : 1 ≤ k)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    sierpinskiApproxMeasure k (E ∩ sierpinskiApproxSet k) = sierpinskiApproxMeasure k E := by
  classical
  rw [sierpinskiApproxMeasure_apply_set hk (E ∩ sierpinskiApproxSet k),
    sierpinskiApproxMeasure_apply_set hk E]
  congr 1; rw [Nat.cast_inj]; congr 1; ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨huW, h⟩; exact ⟨huW, by split_ifs at h ⊢; exact h.1⟩
  · rintro ⟨huW, h⟩
    have hw_ne : u ≠ [] := by
      intro h0; have := mem_sierpinskiWordsFinset_iff.mp huW; rw [h0] at this; simp at this; omega
    rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at h ⊢
    exact ⟨huW, h, cylinderTip_mem_sierpinskiApproxSet hk huW⟩

/-- Any set $E$ containing a point of $A_k$ ($k \ge 1$) has strictly positive $\mu_k$-measure. -/
theorem sierpinskiApproxMeasure_pos_of_mem_approxSet {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin 2)} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hxA : x ∈ sierpinskiApproxSet k) (hxE : x ∈ E) :
    0 < sierpinskiApproxMeasure k E := by
  classical
  rw [sierpinskiApproxSet_eq_iUnion_wordMap hk] at hxA
  rcases mem_iUnion₂.mp hxA with ⟨w, hwW, _, ⟨j, rfl⟩, rfl⟩
  let u : Word (Fin 3) := w ++ [j]
  have huW : u ∈ sierpinskiWordsFinset k := by
    rw [mem_sierpinskiWordsFinset_iff]
    have hw_len := mem_sierpinskiWordsFinset_iff.mp hwW
    simp [u]; omega
  have hu_ne : u ≠ [] := by simp [u]
  have htip : cylinderTip u hu_ne = wordMap sierpinskiSim w (sierpinskiVertex j) := by
    simp [u, cylinderTip]
  rw [sierpinskiApproxMeasure_apply_set hk E, Finset.filter_congr_decidable]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
  rw [Nat.cast_ne_zero]
  refine Finset.card_ne_zero.mpr ⟨u, Finset.mem_filter.mpr ⟨huW, ?_⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hu_ne), htip]
  exact hxE

/-! ### Exact Measure of Finite Unions of $k$-Cylinders -/

private lemma sierpinskiCylinder_inter_pair_subsingleton :
    ∀ {k : ℕ} {u v : Word (Fin 3)} (_hu : u.length = k) (_hv : v.length = k) (_huv : u ≠ v),
      (sierpinskiCylinder u ∩ sierpinskiCylinder v).Subsingleton
  | 0, u, v, hu, hv, huv => by
    cases u <;> cases v <;> simp at hu hv huv
  | m + 1, u, v, hu, hv, huv => by
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        by_cases hab : a = b
        · subst hab
          have huv' : u' ≠ v' := fun h ↦ huv (congr_arg (a :: ·) h)
          rw [sierpinskiCylinder_cons, sierpinskiCylinder_cons,
            ← Set.image_inter (injective_sierpinskiSim a)]
          exact (sierpinskiCylinder_inter_pair_subsingleton (by simpa using hu)
            (by simpa using hv) huv').image _
        · intro x hx y hy
          have hx1 := Set.inter_subset_inter
            (sierpinskiCylinder_append_subset [a] u')
            (sierpinskiCylinder_append_subset [b] v') hx
          have hy1 := Set.inter_subset_inter
            (sierpinskiCylinder_append_subset [a] u')
            (sierpinskiCylinder_append_subset [b] v') hy
          rw [sierpinskiCylinder_inter_eq_singleton hab, mem_singleton_iff] at hx1 hy1
          exact hx1.trans hy1.symm

private lemma sierpinskiMeasure_subsingleton {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : E.Subsingleton) : sierpinskiMeasure E = 0 := by
  rcases hE.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · exact measure_empty
  · have hsub : ({z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere z 0 := by
      simp [Metric.sphere]
    exact le_antisymm ((measure_mono hsub).trans (sierpinskiMeasure_sphere_eq_zero z 0).le)
      bot_le

/-- Exact $\mu^*$-measure of a finite union of distinct $k$-cylinders:
$\mu^*\!\left(\bigcup_{i \in I} S_i\right) = 3^{-k} \#(I)$. -/
theorem sierpinskiMeasure_iUnion_cylinders_eq {k : ℕ} (I : Finset (Fin k → Fin 3)) :
    sierpinskiMeasure (⋃ f ∈ I, sierpinskiCylinder (List.ofFn f)) =
      ENNReal.ofReal ((I.card : ℝ) * (1 / 3 : ℝ) ^ k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert f I hf ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hf, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    have hinter_zero :
        sierpinskiMeasure (sierpinskiCylinder (List.ofFn f) ∩
          ⋃ g ∈ I, sierpinskiCylinder (List.ofFn g)) = 0 := by
      rw [Set.inter_iUnion₂]
      refine le_antisymm
        ((MeasureTheory.measure_biUnion_finset_le (μ := sierpinskiMeasure) I _).trans
          (Finset.sum_nonpos fun g hg ↦ ?_)) bot_le
      have hne_w : List.ofFn f ≠ List.ofFn g := fun h ↦
        hf ((List.ofFn_injective h) ▸ hg)
      exact (sierpinskiMeasure_subsingleton
        (sierpinskiCylinder_inter_pair_subsingleton (by simp : (List.ofFn f).length = k)
          (by simp : (List.ofFn g).length = k) hne_w)).le
    have hmeas_union :=
      measure_union_add_inter (μ := sierpinskiMeasure) (sierpinskiCylinder (List.ofFn f))
        (Finset.measurableSet_biUnion I fun g _ ↦
          (isCompact_sierpinskiCylinder (List.ofFn g)).isClosed.measurableSet)
    rw [hinter_zero, add_zero] at hmeas_union
    simpa [hmeas_union, sierpinskiMeasure_sierpinskiCylinder, List.length_ofFn, add_comm] using ih

end DiscreteApproximations

end Papers.arxiv_2301_08298
