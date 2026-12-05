module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.EuclideanTSPTwwConstr
import Papers.arxiv_2310_04236.KServerLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Twin-Width Lower Bound for Euclidean Steiner Trees and Euclidean TSP (Section 7.2)

Formalization of **Lemma `p:mst-tww-constr`** (`euclideanSteinerTree_gridInflation_ge`) and
**Theorem `p:mst-tww-lb`** (`exists_twinWidth_euclideanTSP_ge`) of Berendsohn, Kozma, and Opler
(`arXiv:2310.04236v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_04236

/-! ### 3. Inductive Steiner Tree Lower Bound (Lemma `p:mst-tww-constr`) -/

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private def InBox (x₀ y₀ w : ℝ) (z : Point2) : Prop :=
  x₀ ≤ xCoord z ∧ xCoord z ≤ x₀ + w ∧ y₀ ≤ yCoord z ∧ yCoord z ≤ y₀ + w

private def OnBoxBdry (x₀ y₀ w : ℝ) (z : Point2) : Prop :=
  InBox x₀ y₀ w z ∧ (xCoord z = x₀ ∨ xCoord z = x₀ + w ∨ yCoord z = y₀ ∨ yCoord z = y₀ + w)

private theorem gridBox_disjoint {d : ℕ} (hd : 3 ≤ d) {p q : Point2}
    (hp : p ∈ scaledCanonicalGrid d) (hq : q ∈ scaledCanonicalGrid d) (hpq : p ≠ q)
    (z : Point2) :
    ¬ (InBox (xCoord p) (yCoord p) (1 / ((d * d : ℕ) : ℝ)) z ∧
       InBox (xCoord q) (yCoord q) (1 / ((d * d : ℕ) : ℝ)) z) := by
  rintro ⟨hzp, hzq⟩
  set s : ℝ := 1 / ((d * d : ℕ) : ℝ)
  have hx : |xCoord p - xCoord q| ≤ s :=
    abs_le.mpr ⟨by linarith [hzq.1, hzp.2.1], by linarith [hzp.1, hzq.2.1]⟩
  have hy : |yCoord p - yCoord q| ≤ s :=
    abs_le.mpr ⟨by linarith [hzq.2.2.1, hzp.2.2.2], by linarith [hzp.2.2.1, hzq.2.2.2]⟩
  have hdist : dist p q ≤ |xCoord p - xCoord q| + |yCoord p - yCoord q| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      simp only [Real.dist_eq, xCoord_def, yCoord_def]
      nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1),
        abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]⟩
  have hge := scaledCanonicalGrid_dist_ge (by omega) hp hq hpq
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : 2 * s < 1 / (d : ℝ) := by
    dsimp [s]; push_cast; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private noncomputable def slab1D (a b lo hi : ℝ) : ℝ × ℝ :=
  if a < b then (max 0 ((lo - a) / (b - a)), min 1 ((hi - a) / (b - a)))
  else if b < a then (max 0 ((hi - a) / (b - a)), min 1 ((lo - a) / (b - a)))
  else if lo ≤ a ∧ a ≤ hi then (0, 1) else (1, 0)

private theorem slab1D_spec (a b lo hi : ℝ) :
    (0 ≤ (slab1D a b lo hi).1 ∧ (slab1D a b lo hi).2 ≤ 1) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → ((lo ≤ a + s * (b - a) ∧ a + s * (b - a) ≤ hi) ↔
      (slab1D a b lo hi).1 ≤ s ∧ s ≤ (slab1D a b lo hi).2)) ∧
    (0 < (slab1D a b lo hi).1 → (slab1D a b lo hi).1 ≤ (slab1D a b lo hi).2 →
      a + (slab1D a b lo hi).1 * (b - a) = lo ∨ a + (slab1D a b lo hi).1 * (b - a) = hi) ∧
    ((slab1D a b lo hi).1 ≤ (slab1D a b lo hi).2 → (slab1D a b lo hi).2 < 1 →
      a + (slab1D a b lo hi).2 * (b - a) = lo ∨ a + (slab1D a b lo hi).2 * (b - a) = hi) := by
  unfold slab1D; split_ifs with h1 h2 h3
  · have hp : 0 < b - a := sub_pos.mpr h1
    refine ⟨⟨le_max_left _ _, min_le_left _ _⟩, fun s h0 h1 ↦ ?_, fun h0 _ ↦ Or.inl ?_,
      fun _ h1 ↦ Or.inr ?_⟩
    · simp only [max_le_iff, le_min_iff, h0, h1, true_and, div_le_iff₀ hp, le_div_iff₀ hp]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_right (le_of_lt ((lt_max_iff.mp h0).resolve_left (lt_irrefl 0))),
        div_mul_cancel₀ _ (ne_of_gt hp)]; ring
    · rw [min_eq_right (le_of_lt ((min_lt_iff.mp h1).resolve_left (lt_irrefl 1))),
        div_mul_cancel₀ _ (ne_of_gt hp)]; ring
  · have hp : 0 < a - b := sub_pos.mpr h2; have hne : b - a ≠ 0 := by linarith
    refine ⟨⟨le_max_left _ _, min_le_left _ _⟩, fun s h0 h1 ↦ ?_, fun h0 _ ↦ Or.inr ?_,
      fun _ h1 ↦ Or.inl ?_⟩
    · have d1 : (hi - a) / (b - a) = (a - hi) / (a - b) := by field_simp; ring
      have d2 : (lo - a) / (b - a) = (a - lo) / (a - b) := by field_simp; ring
      simp only [d1, d2, max_le_iff, le_min_iff, h0, h1, true_and, div_le_iff₀ hp, le_div_iff₀ hp]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_right (le_of_lt ((lt_max_iff.mp h0).resolve_left (lt_irrefl 0))),
        div_mul_cancel₀ _ hne]; ring
    · rw [min_eq_right (le_of_lt ((min_lt_iff.mp h1).resolve_left (lt_irrefl 1))),
        div_mul_cancel₀ _ hne]; ring
  · have hab : b = a := le_antisymm (not_lt.mp h1) (not_lt.mp h2); subst hab
    exact ⟨⟨le_rfl, le_rfl⟩, fun s h0 h1 ↦ by simp [h0, h1, h3], by simp, by simp⟩
  · have hab : b = a := le_antisymm (not_lt.mp h1) (not_lt.mp h2); subst hab
    refine ⟨⟨zero_le_one, zero_le_one⟩, fun s _ _ ↦ ?_,
      fun _ h ↦ by linarith, fun h _ ↦ by linarith⟩
    simp only [sub_self, mul_zero, add_zero, h3, false_iff]; rintro ⟨h1, h2⟩; linarith

private noncomputable def boxSlab (u v : Point2) (x₀ y₀ w : ℝ) : ℝ × ℝ :=
  let sx := slab1D (xCoord u) (xCoord v) x₀ (x₀ + w)
  let sy := slab1D (yCoord u) (yCoord v) y₀ (y₀ + w)
  (max sx.1 sy.1, min sx.2 sy.2)

private theorem boxSlab_spec (u v : Point2) (x₀ y₀ w : ℝ) :
    (0 ≤ (boxSlab u v x₀ y₀ w).1 ∧ (boxSlab u v x₀ y₀ w).2 ≤ 1) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → (InBox x₀ y₀ w (segPt u v s) ↔
      (boxSlab u v x₀ y₀ w).1 ≤ s ∧ s ≤ (boxSlab u v x₀ y₀ w).2)) ∧
    (0 < (boxSlab u v x₀ y₀ w).1 → (boxSlab u v x₀ y₀ w).1 ≤ (boxSlab u v x₀ y₀ w).2 →
      OnBoxBdry x₀ y₀ w (segPt u v (boxSlab u v x₀ y₀ w).1)) ∧
    ((boxSlab u v x₀ y₀ w).1 ≤ (boxSlab u v x₀ y₀ w).2 → (boxSlab u v x₀ y₀ w).2 < 1 →
      OnBoxBdry x₀ y₀ w (segPt u v (boxSlab u v x₀ y₀ w).2)) := by
  have hx := slab1D_spec (xCoord u) (xCoord v) x₀ (x₀ + w)
  have hy := slab1D_spec (yCoord u) (yCoord v) y₀ (y₀ + w)
  have hb : 0 ≤ (boxSlab u v x₀ y₀ w).1 ∧ (boxSlab u v x₀ y₀ w).2 ≤ 1 :=
    ⟨hx.1.1.trans (le_max_left _ _), (min_le_left _ _).trans hx.1.2⟩
  have hiff : ∀ s, 0 ≤ s → s ≤ 1 → (InBox x₀ y₀ w (segPt u v s) ↔
      (boxSlab u v x₀ y₀ w).1 ≤ s ∧ s ≤ (boxSlab u v x₀ y₀ w).2) := fun s h0 h1 ↦ by
    have hxs := hx.2.1 s h0 h1; have hys := hy.2.1 s h0 h1
    simp only [InBox, boxSlab, segPt_def, xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, max_le_iff, le_min_iff]; tauto
  refine ⟨hb, hiff, fun h0 hle ↦ ⟨(hiff _ h0.le (hle.trans hb.2)).mpr ⟨le_rfl, hle⟩, ?_⟩,
    fun hle h1 ↦ ⟨(hiff _ (hb.1.trans hle) h1.le).mpr ⟨hle, le_rfl⟩, ?_⟩⟩
  · simp only [boxSlab] at h0 hle ⊢
    rcases le_total (slab1D (xCoord u) (xCoord v) x₀ (x₀ + w)).1
        (slab1D (yCoord u) (yCoord v) y₀ (y₀ + w)).1 with hm | hm
    · rw [max_eq_right hm] at h0 hle ⊢
      rcases hy.2.2.1 h0 (hle.trans (min_le_right _ _)) with h | h <;>
        [exact Or.inr (Or.inr (Or.inl (by simpa [segPt_def, yCoord_def] using h)));
         exact Or.inr (Or.inr (Or.inr (by simpa [segPt_def, yCoord_def] using h)))]
    · rw [max_eq_left hm] at h0 hle ⊢
      rcases hx.2.2.1 h0 (hle.trans (min_le_left _ _)) with h | h <;>
        [exact Or.inl (by simpa [segPt_def, xCoord_def] using h);
         exact Or.inr (Or.inl (by simpa [segPt_def, xCoord_def] using h))]
  · simp only [boxSlab] at hle h1 ⊢
    rcases le_total (slab1D (xCoord u) (xCoord v) x₀ (x₀ + w)).2
        (slab1D (yCoord u) (yCoord v) y₀ (y₀ + w)).2 with hm | hm
    · rw [min_eq_left hm] at hle h1 ⊢
      rcases hx.2.2.2 ((le_max_left _ _).trans hle) h1 with h | h <;>
        [exact Or.inl (by simpa [segPt_def, xCoord_def] using h);
         exact Or.inr (Or.inl (by simpa [segPt_def, xCoord_def] using h))]
    · rw [min_eq_right hm] at hle h1 ⊢
      rcases hy.2.2.2 ((le_max_right _ _).trans hle) h1 with h | h <;>
        [exact Or.inr (Or.inr (Or.inl (by simpa [segPt_def, yCoord_def] using h)));
         exact Or.inr (Or.inr (Or.inr (by simpa [segPt_def, yCoord_def] using h)))]

private def chain1D : List ℝ → List (ℝ × ℝ)
  | a :: b :: t => (a, b) :: chain1D (b :: t)
  | _ => []

private theorem chain1D_sum_le (f : ℝ → Point2) {c : ℝ}
    (hf : ∀ a b, a ≤ b → dist (f a) (f b) ≤ c * (b - a)) :
    ∀ (xs : List ℝ) {lo hi : ℝ}, xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) → lo ≤ hi →
      0 ≤ c → (((chain1D xs).map fun e ↦ (f e.1, f e.2)).map fun e ↦ dist e.1 e.2).sum ≤
        c * (hi - lo)
  | [], _, _, _, _, h, hc => by
      simp only [chain1D, List.map_nil, List.sum_nil]; exact mul_nonneg hc (sub_nonneg.mpr h)
  | [_], _, _, _, _, h, hc => by
      simp only [chain1D, List.map_nil, List.sum_nil]; exact mul_nonneg hc (sub_nonneg.mpr h)
  | a :: b :: t, lo, hi, hpw, hmem, _, hc => by
      have hab : a ≤ b := List.rel_of_pairwise_cons hpw List.mem_cons_self
      have ha := hmem a List.mem_cons_self
      have hb := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hih := chain1D_sum_le f hf (b :: t) (lo := b) (hi := hi) (List.Pairwise.of_cons hpw)
        (fun x hx ↦ ⟨by rcases List.mem_cons.mp hx with rfl | ht
                        · exact le_rfl
                        · exact List.rel_of_pairwise_cons (List.Pairwise.of_cons hpw) ht,
          (hmem x (List.mem_cons_of_mem _ hx)).2⟩) hb.2 hc
      simp only [chain1D, List.map_cons, List.sum_cons]
      nlinarith [hf a b hab, mul_nonneg hc (sub_nonneg.mpr ha.1)]

private theorem chain1D_rel {R : ℝ → ℝ → Prop} (hr : ∀ x, R x x) (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (xs : List ℝ), (∀ e ∈ chain1D xs, R e.1 e.2) → ∀ a ∈ xs, ∀ b ∈ xs, R a b
  | [], _, _, ha, _, _ => by simp at ha
  | [_], _, a, ha, b, hb => by
      simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact hr _
  | x :: y :: t, hstep, a, ha, b, hb => by
      have hxy : R x y := hstep (x, y) (by simp [chain1D])
      have hih := chain1D_rel hr hs ht (y :: t) fun e he ↦ hstep e (by simp [chain1D, he])
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · exact hr _
      · exact ht hxy (hih y List.mem_cons_self b hbt)
      · exact ht (hih a hat y List.mem_cons_self) (hs hxy)
      · exact hih a hat b hbt

private theorem chain1D_spec : ∀ {xs : List ℝ}, xs.Pairwise (· < ·) →
    (chain1D xs).Nodup ∧
    (∀ e ∈ chain1D xs, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 < e.2 ∧ ∀ c ∈ xs, ¬ (e.1 < c ∧ c < e.2)) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, a < b → (∀ c ∈ xs, ¬ (a < c ∧ c < b)) → (a, b) ∈ chain1D xs)
  | [], _ => ⟨by simp [chain1D], by simp [chain1D], by simp⟩
  | [x], _ => ⟨by simp [chain1D], by simp [chain1D], fun a ha b hb hab _ ↦ by
      simp only [List.mem_singleton] at ha hb; linarith⟩
  | x :: y :: t, hpw => by
      have hxy : x < y := List.rel_of_pairwise_cons hpw List.mem_cons_self
      have hpw' : (y :: t).Pairwise (· < ·) := List.Pairwise.of_cons hpw
      rcases chain1D_spec hpw' with ⟨hnd, hmem, hcov⟩
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ by
          have := (hmem (x, y) h).1
          rcases List.mem_cons.mp this with h1 | h1
          · linarith
          · linarith [List.rel_of_pairwise_cons hpw' h1], hnd⟩,
        fun e he ↦ ?_, fun a ha b hb hab hnb ↦ ?_⟩
      · rcases List.mem_cons.mp he with rfl | ht
        · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, hxy, fun c hc ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · rintro ⟨h1, _⟩; exact lt_irrefl _ h1
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · rintro ⟨_, h2⟩; exact lt_irrefl _ h2
            · rintro ⟨_, h2⟩; linarith [List.rel_of_pairwise_cons hpw' hc'']
        · rcases hmem e ht with ⟨h1, h2, hlt, hno⟩
          refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hlt, fun c hc ↦ ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · rintro ⟨hl, _⟩; linarith [List.rel_of_pairwise_cons hpw h1]
          · exact hno c hc'
      · rcases List.mem_cons.mp ha with rfl | hat
        · rcases List.mem_cons.mp hb with rfl | hbt
          · exact absurd hab (lt_irrefl _)
          · rcases List.mem_cons.mp hbt with rfl | hbt'
            · simp [chain1D]
            · exfalso
              exact hnb y (List.mem_cons_of_mem _ List.mem_cons_self)
                ⟨hxy, List.rel_of_pairwise_cons hpw' hbt'⟩
        · have hb' : b ∈ y :: t := by
            rcases List.mem_cons.mp hb with rfl | hbt
            · exfalso; linarith [List.rel_of_pairwise_cons hpw hat]
            · exact hbt
          exact List.mem_cons_of_mem _ (hcov a hat b hb' hab
            fun c hc ↦ hnb c (List.mem_cons_of_mem _ hc))

private noncomputable def sideEdges (f : ℝ → Point2) (lo hi : ℝ) (P : Point2 → Prop)
    (coord : Point2 → ℝ) (W : Finset Point2) : List (Point2 × Point2) := by
  classical
  exact (chain1D (({lo, hi} ∪ (W.filter P).image coord).sort (· ≤ ·))).map fun e ↦ (f e.1, f e.2)

private theorem sideEdges_sum_le {f : ℝ → Point2} {lo hi : ℝ} {P : Point2 → Prop}
    {coord : Point2 → ℝ} (hf : ∀ a b, a ≤ b → dist (f a) (f b) ≤ b - a)
    (hP : ∀ z, P z → lo ≤ coord z ∧ coord z ≤ hi) (hlo : lo ≤ hi) (W : Finset Point2) :
    ((sideEdges f lo hi P coord W).map fun e ↦ dist e.1 e.2).sum ≤ hi - lo := by
  classical
  have h := chain1D_sum_le f (c := 1) (fun a b hab ↦ by simpa using hf a b hab)
    (({lo, hi} ∪ (W.filter P).image coord).sort (· ≤ ·)) (Finset.pairwise_sort _ _)
    (fun t ht ↦ by
      rw [Finset.mem_sort, Finset.mem_union] at ht; rcases ht with ht | ht
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
        exact hP z (Finset.mem_filter.mp hz).2) hlo zero_le_one
  simpa [sideEdges] using h

private theorem sideEdges_reach {f : ℝ → Point2} {lo hi : ℝ} {P : Point2 → Prop}
    {coord : Point2 → ℝ} {W : Finset Point2} {a b : ℝ}
    (ha : a = lo ∨ a = hi ∨ ∃ z ∈ W, P z ∧ coord z = a)
    (hb : b = lo ∨ b = hi ∨ ∃ z ∈ W, P z ∧ coord z = b) :
    EdgeReach (sideEdges f lo hi P coord W) (f a) (f b) := by
  classical
  have hmem : ∀ x, (x = lo ∨ x = hi ∨ ∃ z ∈ W, P z ∧ coord z = x) →
      x ∈ ({lo, hi} ∪ (W.filter P).image coord) := fun x hx ↦ by
    rcases hx with rfl | rfl | ⟨z, hzW, hPz, rfl⟩
    · simp
    · simp
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzW, hPz⟩, rfl⟩)
  exact chain1D_rel (R := fun x y ↦ EdgeReach (sideEdges f lo hi P coord W) (f x) (f y))
    (fun _ ↦ .refl) (fun h ↦ h.symm) (fun h1 h2 ↦ h1.trans h2) _
    (fun e he ↦ .step (by dsimp [sideEdges]; exact List.mem_map.mpr ⟨e, he, rfl⟩)) a
    ((Finset.mem_sort _).mpr (hmem a ha)) b ((Finset.mem_sort _).mpr (hmem b hb))

private noncomputable def boxBdryEdges (x₀ y₀ w : ℝ) (W : Finset Point2) :
    List (Point2 × Point2) :=
  sideEdges (mkPoint2 · y₀) x₀ (x₀ + w) (fun z ↦ InBox x₀ y₀ w z ∧ yCoord z = y₀) xCoord W ++
  sideEdges (mkPoint2 (x₀ + w) ·) y₀ (y₀ + w)
    (fun z ↦ InBox x₀ y₀ w z ∧ xCoord z = x₀ + w) yCoord W ++
  sideEdges (mkPoint2 · (y₀ + w)) x₀ (x₀ + w)
    (fun z ↦ InBox x₀ y₀ w z ∧ yCoord z = y₀ + w) xCoord W ++
  sideEdges (mkPoint2 x₀ ·) y₀ (y₀ + w) (fun z ↦ InBox x₀ y₀ w z ∧ xCoord z = x₀) yCoord W

private theorem boxBdryEdges_sum_le {x₀ y₀ w : ℝ} (hw : 0 ≤ w) (W : Finset Point2) :
    ((boxBdryEdges x₀ y₀ w W).map fun e ↦ dist e.1 e.2).sum ≤ 4 * w := by
  simp only [boxBdryEdges, List.map_append, List.sum_append]
  have h1 := sideEdges_sum_le (f := (mkPoint2 · y₀)) (lo := x₀) (hi := x₀ + w)
    (P := fun z ↦ InBox x₀ y₀ w z ∧ yCoord z = y₀) (coord := xCoord)
    (fun a b h ↦ dist_mkPoint2_y_eq h) (fun z h ↦ ⟨h.1.1, h.1.2.1⟩) (by linarith) W
  have h2 := sideEdges_sum_le (f := (mkPoint2 (x₀ + w) ·)) (lo := y₀) (hi := y₀ + w)
    (P := fun z ↦ InBox x₀ y₀ w z ∧ xCoord z = x₀ + w) (coord := yCoord)
    (fun a b h ↦ dist_mkPoint2_x_eq h) (fun z h ↦ ⟨h.1.2.2.1, h.1.2.2.2⟩) (by linarith) W
  have h3 := sideEdges_sum_le (f := (mkPoint2 · (y₀ + w))) (lo := x₀) (hi := x₀ + w)
    (P := fun z ↦ InBox x₀ y₀ w z ∧ yCoord z = y₀ + w) (coord := xCoord)
    (fun a b h ↦ dist_mkPoint2_y_eq h) (fun z h ↦ ⟨h.1.1, h.1.2.1⟩) (by linarith) W
  have h4 := sideEdges_sum_le (f := (mkPoint2 x₀ ·)) (lo := y₀) (hi := y₀ + w)
    (P := fun z ↦ InBox x₀ y₀ w z ∧ xCoord z = x₀) (coord := yCoord)
    (fun a b h ↦ dist_mkPoint2_x_eq h) (fun z h ↦ ⟨h.1.2.2.1, h.1.2.2.2⟩) (by linarith) W
  linarith

private theorem boxBdryEdges_reach {x₀ y₀ w : ℝ} {W : Finset Point2} {z : Point2}
    (hzW : z ∈ W) (hzB : OnBoxBdry x₀ y₀ w z) :
    EdgeReach (boxBdryEdges x₀ y₀ w W) z (mkPoint2 x₀ y₀) := by
  classical
  have hL : ∀ {A B C D : List (Point2 × Point2)} {a b}, EdgeReach A a b →
      EdgeReach (A ++ B ++ C ++ D) a b := fun h ↦ h.mono fun _ he ↦ by simp [he]
  have hM1 : ∀ {A B C D : List (Point2 × Point2)} {a b}, EdgeReach B a b →
      EdgeReach (A ++ B ++ C ++ D) a b := fun h ↦ h.mono fun _ he ↦ by simp [he]
  have hM2 : ∀ {A B C D : List (Point2 × Point2)} {a b}, EdgeReach C a b →
      EdgeReach (A ++ B ++ C ++ D) a b := fun h ↦ h.mono fun _ he ↦ by simp [he]
  have hR : ∀ {A B C D : List (Point2 × Point2)} {a b}, EdgeReach D a b →
      EdgeReach (A ++ B ++ C ++ D) a b := fun h ↦ h.mono fun _ he ↦ by simp [he]
  rcases hzB with ⟨hin, hx0 | hxw | hy0 | hyw⟩
  · rw [show z = mkPoint2 x₀ (yCoord z) from point2_ext (by simp [hx0]) (by simp)]
    exact hR (sideEdges_reach (Or.inr (Or.inr ⟨z, hzW, ⟨hin, hx0⟩, rfl⟩)) (Or.inl rfl))
  · rw [show z = mkPoint2 (x₀ + w) (yCoord z) from point2_ext (by simp [hxw]) (by simp)]
    exact (hM1 (sideEdges_reach (Or.inr (Or.inr ⟨z, hzW, ⟨hin, hxw⟩, rfl⟩)) (Or.inl rfl))).trans
      (hL (sideEdges_reach (a := x₀ + w) (b := x₀) (Or.inr (Or.inl rfl)) (Or.inl rfl)))
  · rw [show z = mkPoint2 (xCoord z) y₀ from point2_ext (by simp) (by simp [hy0])]
    exact hL (sideEdges_reach (Or.inr (Or.inr ⟨z, hzW, ⟨hin, hy0⟩, rfl⟩)) (Or.inl rfl))
  · rw [show z = mkPoint2 (xCoord z) (y₀ + w) from point2_ext (by simp) (by simp [hyw])]
    exact (hM2 (sideEdges_reach (Or.inr (Or.inr ⟨z, hzW, ⟨hin, hyw⟩, rfl⟩)) (Or.inl rfl))).trans
      (hR (sideEdges_reach (a := y₀ + w) (b := y₀) (Or.inr (Or.inl rfl)) (Or.inl rfl)))

private noncomputable def inBoxWt (s : ℝ) (e : Point2 × Point2) (p : Point2) : ℝ :=
  let ab := boxSlab e.1 e.2 (xCoord p) (yCoord p) s
  if ab.1 ≤ ab.2 then (ab.2 - ab.1) * dist e.1 e.2 else 0

private theorem inside_box_steiner_bound {Q : Finset Point2} (hQne : Q.Nonempty)
    {E : List (Point2 × Point2)} (hconn : ∀ a ∈ Q, ∀ b ∈ Q, EdgeReach E a b)
    {p : Point2} {s : ℝ} (hs : 0 ≤ s) (hQin : ∀ q ∈ Q, InBox (xCoord p) (yCoord p) s q) :
    euclideanSteinerTree Q ≤ (E.map fun e ↦ inBoxWt s e p).sum + 4 * s := by
  classical
  let chords : List (Point2 × Point2) :=
    (E.filter fun e ↦ (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 ≤
        (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2).map fun e ↦
      (segPt e.1 e.2 (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1,
       segPt e.1 e.2 (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2)
  let Wp : Finset Point2 := chords.toFinset.biUnion fun e ↦ {e.1, e.2}
  let Ep := boxBdryEdges (xCoord p) (yCoord p) s Wp ++ chords
  let proj : Point2 → Point2 := fun z ↦ if InBox (xCoord p) (yCoord p) s z then z else p
  have hp_mk : p = mkPoint2 (xCoord p) (yCoord p) := point2_ext (by simp) (by simp)
  have hstep : ∀ {u v : Point2}, (u, v) ∈ E → EdgeReach Ep (proj u) (proj v) := by
    intro u v huv
    have hsp := boxSlab_spec u v (xCoord p) (yCoord p) s
    set α := (boxSlab u v (xCoord p) (yCoord p) s).1
    set β := (boxSlab u v (xCoord p) (yCoord p) s).2
    by_cases hab : α ≤ β
    · have hch : (segPt u v α, segPt u v β) ∈ chords :=
        List.mem_map.mpr ⟨(u, v), List.mem_filter.mpr ⟨huv, decide_eq_true hab⟩, rfl⟩
      have hW : segPt u v α ∈ Wp ∧ segPt u v β ∈ Wp :=
        ⟨Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hch, by simp⟩,
         Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hch, by simp⟩⟩
      have hru : EdgeReach Ep (proj u) (segPt u v α) := by
        by_cases hu : InBox (xCoord p) (yCoord p) s u
        · have hα0 : α = 0 :=
            le_antisymm ((hsp.2.1 0 le_rfl zero_le_one).mp
              (by simpa [segPt_def] using hu)).1 hsp.1.1
          rw [show proj u = segPt u v α by simp [proj, hu, hα0, segPt_def]]; exact .refl
        · have hαp : 0 < α := lt_of_le_of_ne hsp.1.1 fun h0 ↦
            hu (by simpa [segPt_def] using
              ((hsp.2.1 0 le_rfl zero_le_one).mpr ⟨h0.symm.le, h0.le.trans hab⟩))
          rw [show proj u = mkPoint2 (xCoord p) (yCoord p) from by
            rw [← hp_mk]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu]
          exact ((boxBdryEdges_reach hW.1 (hsp.2.2.1 hαp hab)).mono
            fun _ ↦ List.mem_append_left _).symm
      have hrv : EdgeReach Ep (segPt u v β) (proj v) := by
        by_cases hv : InBox (xCoord p) (yCoord p) s v
        · have hβ1 : β = 1 :=
            le_antisymm hsp.1.2 ((hsp.2.1 1 zero_le_one le_rfl).mp
              (by simpa [segPt_def] using hv)).2
          rw [show segPt u v β = proj v by simp [proj, hv, hβ1, segPt_def]]; exact .refl
        · have hβl : β < 1 := lt_of_le_of_ne hsp.1.2 fun h1 ↦
            hv (by simpa [segPt_def] using
              ((hsp.2.1 1 zero_le_one le_rfl).mpr ⟨hab.trans h1.le, h1.symm.le⟩))
          rw [show proj v = mkPoint2 (xCoord p) (yCoord p) from by
            rw [← hp_mk]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hv]
          exact (boxBdryEdges_reach hW.2 (hsp.2.2.2 hab hβl)).mono fun _ ↦ List.mem_append_left _
      exact hru.trans ((EdgeReach.step (List.mem_append_right _ hch)).trans hrv)
    · have hu : ¬ InBox (xCoord p) (yCoord p) s u := fun h ↦
        hab (le_trans ((hsp.2.1 0 le_rfl zero_le_one).mp (by simpa [segPt_def] using h)).1
          ((hsp.2.1 0 le_rfl zero_le_one).mp (by simpa [segPt_def] using h)).2)
      have hv : ¬ InBox (xCoord p) (yCoord p) s v := fun h ↦
        hab (le_trans ((hsp.2.1 1 zero_le_one le_rfl).mp (by simpa [segPt_def] using h)).1
          ((hsp.2.1 1 zero_le_one le_rfl).mp (by simpa [segPt_def] using h)).2)
      rw [show proj u = proj v by simp [proj, hu, hv]]; exact .refl
  have hlift : ∀ {a b}, EdgeReach E a b → EdgeReach Ep (proj a) (proj b) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      rcases hst with hm | hm <;> [exact ih.trans (hstep hm); exact ih.trans (hstep hm).symm]
  have hch_sum : (chords.map fun e ↦ dist e.1 e.2).sum = (E.map fun e ↦ inBoxWt s e p).sum := by
    dsimp [chords]; rw [List.map_map]; clear hconn hstep hlift Ep Wp
    induction E with
    | nil => simp
    | cons e rest ihL =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hab : (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 ≤
          (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2
      · simp only [hab, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Function.comp_apply,
          dist_segPt, ihL, inBoxWt]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, ihL, inBoxWt, zero_add]
  have hle := euclideanSteinerTree_le_of_edgeReach hQne Ep fun a ha b hb ↦ by
    simpa [proj, hQin a ha, hQin b hb] using hlift (hconn a ha b hb)
  dsimp [Ep] at hle; rw [List.map_append, List.sum_append, hch_sum] at hle
  linarith [boxBdryEdges_sum_le (x₀ := xCoord p) (y₀ := yCoord p) hs Wp]

private theorem outside_boxes_steiner_bound {d : ℕ} (hd : 3 ≤ d) {E : List (Point2 × Point2)}
    (hconn : ∀ p ∈ scaledCanonicalGrid d, ∀ q ∈ scaledCanonicalGrid d,
      ∃ a b, InBox (xCoord p) (yCoord p) (1 / ((d * d : ℕ) : ℝ)) a ∧
        InBox (xCoord q) (yCoord q) (1 / ((d * d : ℕ) : ℝ)) b ∧ EdgeReach E a b) :
    euclideanSteinerTree (scaledCanonicalGrid d) +
      ∑ p ∈ scaledCanonicalGrid d, (E.map fun e ↦ inBoxWt (1 / ((d * d : ℕ) : ℝ)) e p).sum ≤
      (E.map fun e ↦ dist e.1 e.2).sum + 4 := by
  classical
  set s : ℝ := 1 / ((d * d : ℕ) : ℝ)
  have hs_pos : 0 < s := by positivity
  have hGne : (scaledCanonicalGrid d).Nonempty :=
    Finset.card_pos.mp (by rw [card_scaledCanonicalGrid (by omega)]; positivity)
  let act : Point2 × Point2 → Finset Point2 := fun e ↦
    (scaledCanonicalGrid d).filter fun p ↦
      (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 ≤ (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2
  have hact_disj : ∀ e {p q}, p ∈ act e → q ∈ act e → p ≠ q →
      (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2 < (boxSlab e.1 e.2 (xCoord q) (yCoord q) s).1 ∨
      (boxSlab e.1 e.2 (xCoord q) (yCoord q) s).2 <
        (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 := by
    intro e p q hp hq hpq; by_contra hnot; push Not at hnot
    have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
    let tm := max (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1
      (boxSlab e.1 e.2 (xCoord q) (yCoord q) s).1
    have ht0 : 0 ≤ tm := (boxSlab_spec e.1 e.2 _ _ s).1.1.trans (le_max_left _ _)
    have ht1 : tm ≤ 1 := max_le (hp'.2.trans (boxSlab_spec e.1 e.2 _ _ s).1.2)
      (hq'.2.trans (boxSlab_spec e.1 e.2 _ _ s).1.2)
    exact gridBox_disjoint hd hp'.1 hq'.1 hpq (segPt e.1 e.2 tm)
      ⟨((boxSlab_spec e.1 e.2 _ _ s).2.1 tm ht0 ht1).mpr ⟨le_max_left _ _, max_le hp'.2 hnot.1⟩,
       ((boxSlab_spec e.1 e.2 _ _ s).2.1 tm ht0 ht1).mpr ⟨le_max_right _ _, max_le hnot.2 hq'.2⟩⟩
  let Te : Point2 × Point2 → Finset ℝ := fun e ↦
    {0, 1} ∪ (act e).biUnion fun p ↦
      {(boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1, (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2}
  let isIn : Point2 × Point2 → ℝ × ℝ → Prop := fun e ab ↦ ∃ p ∈ act e,
    ab.1 = (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 ∧
    ab.2 = (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2
  have hTe_bd : ∀ e t, t ∈ Te e → 0 ≤ t ∧ t ≤ 1 := fun e t ht ↦ by
    rcases Finset.mem_union.mp ht with ht | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases Finset.mem_biUnion.mp ht with ⟨p, hp, ht'⟩
      have hsp := (boxSlab_spec e.1 e.2 (xCoord p) (yCoord p) s).1
      have hle := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hTe_nb : ∀ e {p}, p ∈ act e → ∀ c ∈ Te e,
      ¬ ((boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 < c ∧
         c < (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2) := by
    intro e p hp c hc ⟨h1, h2⟩
    have hsp := (boxSlab_spec e.1 e.2 (xCoord p) (yCoord p) s).1
    rcases Finset.mem_union.mp hc with hc | hc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> linarith
    · rcases Finset.mem_biUnion.mp hc with ⟨q, hq, hc'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      by_cases hpq : p = q
      · subst hpq; rcases hc' with rfl | rfl <;> linarith
      · have hqle := (Finset.mem_filter.mp hq).2
        rcases hact_disj e hp hq hpq with hd1 | hd1 <;> rcases hc' with rfl | rfl <;> linarith
  let outPairs : Point2 × Point2 → List (ℝ × ℝ) := fun e ↦
    (chain1D ((Te e).sort (· ≤ ·))).filter fun ab ↦ ¬ isIn e ab
  let outSegs : List (Point2 × Point2) := E.flatMap fun e ↦
    (outPairs e).map fun ab ↦ (segPt e.1 e.2 ab.1, segPt e.1 e.2 ab.2)
  have hsum_le : (outSegs.map fun e ↦ dist e.1 e.2).sum +
      ∑ p ∈ scaledCanonicalGrid d, (E.map fun e ↦ inBoxWt s e p).sum ≤
      (E.map fun e ↦ dist e.1 e.2).sum := by
    have hcomm : ∀ L : List (Point2 × Point2),
        ∑ p ∈ scaledCanonicalGrid d, (L.map fun e ↦ inBoxWt s e p).sum =
        (L.map fun e ↦ ∑ p ∈ scaledCanonicalGrid d, inBoxWt s e p).sum := fun L ↦ by
      induction L with | nil => simp | cons e _ ih => simp [Finset.sum_add_distrib, ih]
    have hpart : ∀ (L : List (ℝ × ℝ)) (P : ℝ × ℝ → Prop) (f : ℝ × ℝ → ℝ),
        ((L.filter fun x ↦ ¬ P x).map f).sum + ((L.filter fun x ↦ P x).map f).sum =
        (L.map f).sum := fun L P f ↦ by
      induction L with
      | nil => simp
      | cons x t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : P x <;>
          simp only [h, decide_true, decide_false, not_true_eq_false, not_false_eq_true,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> linarith
    have hper : ∀ e, (((outPairs e).map fun ab ↦ (segPt e.1 e.2 ab.1, segPt e.1 e.2 ab.2)).map
        fun x ↦ dist x.1 x.2).sum + ∑ p ∈ scaledCanonicalGrid d, inBoxWt s e p ≤ dist e.1 e.2 := by
      intro e; rcases chain1D_spec (Finset.sortedLT_sort (Te e)).pairwise with ⟨hnd, _, hcov⟩
      let wf : ℝ × ℝ → ℝ := fun ab ↦ dist (segPt e.1 e.2 ab.1) (segPt e.1 e.2 ab.2)
      have htot := chain1D_sum_le (segPt e.1 e.2) (c := dist e.1 e.2)
        (fun a b hab ↦ by
          rw [dist_segPt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
        ((Te e).sort (· ≤ ·)) (Finset.pairwise_sort _ _)
        (fun x hx ↦ hTe_bd e x ((Finset.mem_sort _).mp hx)) zero_le_one dist_nonneg
      have hin_le : ∑ p ∈ scaledCanonicalGrid d, inBoxWt s e p ≤
          (((chain1D ((Te e).sort (· ≤ ·))).filter (isIn e)).map wf).sum := by
        let actPos := (act e).filter fun p ↦
          (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 < (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2
        have h1 : ∑ p ∈ scaledCanonicalGrid d, inBoxWt s e p = ∑ p ∈ actPos,
            wf ((boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1,
                (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2) := by
          rw [show ∑ p ∈ scaledCanonicalGrid d, inBoxWt s e p = ∑ p ∈ act e,
              ((boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2 -
                (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1) * dist e.1 e.2 from by
            rw [Finset.sum_filter]; rfl]
          rw [← Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp ↦ by
            have hle := (Finset.mem_filter.mp hp).2
            have hnl : ¬ (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 <
                (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2 :=
              fun h ↦ hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
            have : (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).1 =
                (boxSlab e.1 e.2 (xCoord p) (yCoord p) s).2 := le_antisymm hle (not_lt.mp hnl)
            simp [this]]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hlt := (Finset.mem_filter.mp hp).2
          dsimp [wf]; rw [dist_segPt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
        rw [h1, ← List.sum_toFinset _ (hnd.filter _)]
        refine (Finset.sum_image fun p hp q hq hEq ↦ by
          by_contra hpq; have h1' := congrArg Prod.fst hEq
          rcases hact_disj e (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq with
            h | h <;>
            linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (fun ab hab ↦ by
            rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
            have hpA := (Finset.mem_filter.mp hp).1; have hlt := (Finset.mem_filter.mp hp).2
            refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcov _
              ((Finset.mem_sort _).mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p, hpA, by simp⟩)))
              _ ((Finset.mem_sort _).mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p, hpA, by simp⟩)))
              hlt fun c hc ↦ hTe_nb e hpA c ((Finset.mem_sort _).mp hc),
              decide_eq_true ⟨p, hpA, rfl, rfl⟩⟩)) fun _ _ _ ↦ dist_nonneg)
      have hp' := hpart (chain1D ((Te e).sort (· ≤ ·))) (isIn e) wf
      have htot' : ((chain1D ((Te e).sort (· ≤ ·))).map wf).sum ≤ dist e.1 e.2 := by
        simpa only [List.map_map, Function.comp_def, wf, sub_zero, mul_one] using htot
      have hgoal : (((outPairs e).map fun ab ↦ (segPt e.1 e.2 ab.1, segPt e.1 e.2 ab.2)).map
          fun x ↦ dist x.1 x.2).sum = ((outPairs e).map wf).sum := by
        simp only [List.map_map, Function.comp_def, wf]
      rw [hgoal]; dsimp only [outPairs]
      refine (add_le_add le_rfl hin_le).trans ((?_ : _ = _).le.trans htot')
      convert hp'
    rw [hcomm E]; dsimp [outSegs]; rw [List.map_flatMap, list_sum_flatMap]
    clear hconn hcomm
    induction E with
    | nil => simp
    | cons e _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hper e]
  let WO : Finset Point2 := outSegs.toFinset.biUnion fun e ↦ {e.1, e.2}
  let allBdry : List (Point2 × Point2) :=
    (scaledCanonicalGrid d).toList.flatMap fun p ↦ boxBdryEdges (xCoord p) (yCoord p) s WO
  let EO := allBdry ++ outSegs
  let projO : Point2 → Point2 := fun z ↦
    if h : ∃ p ∈ scaledCanonicalGrid d, InBox (xCoord p) (yCoord p) s z then h.choose else z
  have hproj_in : ∀ {p}, p ∈ scaledCanonicalGrid d → ∀ z,
      InBox (xCoord p) (yCoord p) s z → projO z = p := fun {p} hp z hz ↦ by
    have h : ∃ q ∈ scaledCanonicalGrid d, InBox (xCoord q) (yCoord q) s z := ⟨p, hp, hz⟩
    simp only [projO, h, ↓reduceDIte]; by_contra hne
    exact gridBox_disjoint hd h.choose_spec.1 hp hne z ⟨h.choose_spec.2, hz⟩
  have hbdry : ∀ {p}, p ∈ scaledCanonicalGrid d → ∀ {z}, z ∈ WO →
      OnBoxBdry (xCoord p) (yCoord p) s z → EdgeReach EO z p := fun {p} hp {z} hzW hzB ↦ by
    rw [show p = mkPoint2 (xCoord p) (yCoord p) from point2_ext (by simp) (by simp)]
    exact (boxBdryEdges_reach hzW hzB).mono fun e he ↦
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr hp, he⟩)
  have hstepO : ∀ {u v}, (u, v) ∈ E → EdgeReach EO (projO u) (projO v) := by
    intro u v huv; rcases chain1D_spec (Finset.sortedLT_sort (Te (u, v))).pairwise with ⟨_, hmem, _⟩
    have hseg : ∀ ab ∈ chain1D ((Te (u, v)).sort (· ≤ ·)),
        EdgeReach EO (projO (segPt u v ab.1)) (projO (segPt u v ab.2)) := by
      intro ⟨a, b⟩ hab; rcases hmem (a, b) hab with ⟨haS, hbS, hlt, hno⟩
      have haT := (Finset.mem_sort _).mp haS; have hbT := (Finset.mem_sort _).mp hbS
      have ha01 := hTe_bd (u, v) a haT; have hb01 := hTe_bd (u, v) b hbT
      by_cases hin : isIn (u, v) (a, b)
      · rcases hin with ⟨p, hp, rfl, rfl⟩
        have hpG := (Finset.mem_filter.mp hp).1; have hple := (Finset.mem_filter.mp hp).2
        have hsp := boxSlab_spec u v (xCoord p) (yCoord p) s
        rw [hproj_in hpG _ ((hsp.2.1 _ hsp.1.1 (hple.trans hsp.1.2)).mpr ⟨le_rfl, hple⟩),
          hproj_in hpG _ ((hsp.2.1 _ (hsp.1.1.trans hple) hsp.1.2).mpr ⟨hple, le_rfl⟩)]
        exact .refl
      · have hm : (segPt u v a, segPt u v b) ∈ outSegs := List.mem_flatMap.mpr
          ⟨(u, v), huv, List.mem_map.mpr
            ⟨(a, b), List.mem_filter.mpr ⟨hab, decide_eq_true hin⟩, rfl⟩⟩
        have hWa : segPt u v a ∈ WO := Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hm, by simp⟩
        have hWb : segPt u v b ∈ WO := Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hm, by simp⟩
        have hL : EdgeReach EO (projO (segPt u v a)) (segPt u v a) := by
          by_cases hex : ∃ q ∈ scaledCanonicalGrid d, InBox (xCoord q) (yCoord q) s (segPt u v a)
          · rcases hex with ⟨q, hq, hqin⟩; rw [hproj_in hq _ hqin]
            have hsp := boxSlab_spec u v (xCoord q) (yCoord q) s
            have ht := (hsp.2.1 a ha01.1 ha01.2).mp hqin
            have hqA : q ∈ act (u, v) := Finset.mem_filter.mpr ⟨hq, ht.1.trans ht.2⟩
            have hβ : (boxSlab u v (xCoord q) (yCoord q) s).2 = a := by
              by_contra hne; have hal : a < (boxSlab u v (xCoord q) (yCoord q) s).2 :=
                lt_of_le_of_ne ht.2 (Ne.symm hne)
              have hae : a = (boxSlab u v (xCoord q) (yCoord q) s).1 := le_antisymm
                (not_lt.mp fun h ↦ hTe_nb (u, v) hqA a haT ⟨h, hal⟩) ht.1
              have hbe : b = (boxSlab u v (xCoord q) (yCoord q) s).2 := le_antisymm
                (not_lt.mp fun h ↦ hno _ ((Finset.mem_sort _).mpr (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q, hqA, by simp⟩))) ⟨hal, h⟩)
                (not_lt.mp fun h ↦ hTe_nb (u, v) hqA b hbT ⟨hae ▸ hlt, h⟩)
              exact hin ⟨q, hqA, hae, hbe⟩
            exact (hbdry hq hWa (hβ ▸ hsp.2.2.2 (ht.1.trans ht.2)
              (hβ.symm ▸ hlt.trans_le hb01.2))).symm
          · rw [show projO (segPt u v a) = segPt u v a by simp [projO, hex]]; exact .refl
        have hR : EdgeReach EO (segPt u v b) (projO (segPt u v b)) := by
          by_cases hex : ∃ q ∈ scaledCanonicalGrid d, InBox (xCoord q) (yCoord q) s (segPt u v b)
          · rcases hex with ⟨q, hq, hqin⟩; rw [hproj_in hq _ hqin]
            have hsp := boxSlab_spec u v (xCoord q) (yCoord q) s
            have ht := (hsp.2.1 b hb01.1 hb01.2).mp hqin
            have hqA : q ∈ act (u, v) := Finset.mem_filter.mpr ⟨hq, ht.1.trans ht.2⟩
            have hα : (boxSlab u v (xCoord q) (yCoord q) s).1 = b := by
              by_contra hne; have hbl : (boxSlab u v (xCoord q) (yCoord q) s).1 < b :=
                lt_of_le_of_ne ht.1 hne
              have hbe : b = (boxSlab u v (xCoord q) (yCoord q) s).2 := le_antisymm ht.2
                (not_lt.mp fun h ↦ hTe_nb (u, v) hqA b hbT ⟨hbl, h⟩)
              have hae : a = (boxSlab u v (xCoord q) (yCoord q) s).1 := le_antisymm
                (not_lt.mp fun h ↦ hTe_nb (u, v) hqA a haT ⟨h, hbe ▸ hlt⟩)
                (not_lt.mp fun h ↦ hno _ ((Finset.mem_sort _).mpr (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q, hqA, by simp⟩))) ⟨h, hbl⟩)
              exact hin ⟨q, hqA, hae, hbe⟩
            exact hbdry hq hWb (hα ▸ hsp.2.2.1 (hα.symm ▸ ha01.1.trans_lt hlt) (ht.1.trans ht.2))
          · rw [show projO (segPt u v b) = segPt u v b by simp [projO, hex]]; exact .refl
        exact hL.trans ((EdgeReach.step (List.mem_append_right _ hm)).trans hR)
    simpa [segPt_def] using chain1D_rel (R := fun x y ↦ EdgeReach EO (projO (segPt u v x))
      (projO (segPt u v y))) (fun _ ↦ .refl) (fun h ↦ h.symm) (fun h1 h2 ↦ h1.trans h2) _ hseg
      0 ((Finset.mem_sort _).mpr (by simp [Te])) 1 ((Finset.mem_sort _).mpr (by simp [Te]))
  have hlift : ∀ {a b}, EdgeReach E a b → EdgeReach EO (projO a) (projO b) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hst ih => rcases hst with hm | hm <;>
        [exact ih.trans (hstepO hm); exact ih.trans (hstepO hm).symm]
  have hallBdry_le : (allBdry.map fun e ↦ dist e.1 e.2).sum ≤ 4 := by
    dsimp [allBdry]; rw [List.map_flatMap, list_sum_flatMap,
      ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    calc ∑ p ∈ scaledCanonicalGrid d,
          ((boxBdryEdges (xCoord p) (yCoord p) s WO).map fun e ↦ dist e.1 e.2).sum
      _ ≤ ∑ _p ∈ scaledCanonicalGrid d, (4 * s) :=
          Finset.sum_le_sum fun _ _ ↦ boxBdryEdges_sum_le hs_pos.le WO
      _ = 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_scaledCanonicalGrid (by omega)]
          have hd2 : ((d * d : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp [s]; field_simp
  have hEO_le := euclideanSteinerTree_le_of_edgeReach hGne EO fun p hp q hq ↦ by
    rcases hconn p hp q hq with ⟨a, b, ha, hb, hab⟩
    have hr := hlift hab; rwa [hproj_in hp a ha, hproj_in hq b hb] at hr
  dsimp [EO] at hEO_le; rw [List.map_append, List.sum_append] at hEO_le; linarith

/-- **Section 7.2, Lemma `p:mst-tww-constr`**: for every `d ≥ 40` and `t ≥ 1`, the minimum
Euclidean Steiner tree weight of the iterated grid inflation `P^d_t` satisfies
`MStT(P^d_t) ≥ (d / 5) * t`. -/
theorem euclideanSteinerTree_gridInflation_ge {d : ℕ} (hd : 40 ≤ d) :
    ∀ {t : ℕ}, 1 ≤ t → (d : ℝ) / 5 * (t : ℝ) ≤ euclideanSteinerTree (gridInflationPoints d t)
  | 0, ht => by omega
  | 1, _ => by
      rw [gridInflationPoints_one, Nat.cast_one, mul_one]
      have : (0 : ℝ) ≤ (d : ℝ) := by positivity
      linarith [euclideanSteinerTree_scaledCanonicalGrid_ge (d := d) (by omega)]
  | t + 2, _ => by
      classical
      have ih := euclideanSteinerTree_gridInflation_ge hd (t := t + 1) (by omega)
      have hPne : (gridInflationPoints d (t + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gridInflationPoints (by omega) (by omega)]; positivity)
      have hP2ne : (gridInflationPoints d (t + 2)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gridInflationPoints (by omega) (by omega)]; positivity)
      have : Nonempty ↥(gridInflationPoints d (t + 2)) := hP2ne.to_subtype
      rcases (SimpleGraph.connected_top (V := ↥(gridInflationPoints d (t + 2)))).exists_isTree_le
        with ⟨T₀, _, hT₀⟩
      rw [euclideanSteinerTree_def]
      refine le_csInf ⟨euclideanGraphWeight _ T₀, _, Finset.Subset.refl _, hP2ne, T₀, hT₀, rfl⟩ ?_
      rintro w ⟨S, hPS, _, T, hT, rfl⟩
      set s : ℝ := 1 / ((d * d : ℕ) : ℝ)
      have hs_pos : 0 < s := by positivity
      let _inst : Fintype ↑T.edgeSet :=
        @Subtype.fintype (Sym2 ↥S) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
      let E : List (Point2 × Point2) :=
        T.edgeFinset.toList.map fun e ↦ (e.out.1.val, e.out.2.val)
      have hE_sum : (E.map fun e ↦ dist e.1 e.2).sum = euclideanGraphWeight S T := by
        rw [euclideanGraphWeight_def, List.map_map,
          ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
        conv_rhs => rw [← hq]
        rfl
      have hwk : ∀ {x y : ↥S}, T.Walk x y → EdgeReach E x.val y.val := fun w ↦ by
        induction w with
        | nil => exact .refl
        | @cons x y _ hxy _ ihw =>
          have hmem : (s(x, y).out.1.val, s(x, y).out.2.val) ∈ E :=
            List.mem_map.mpr
              ⟨s(x, y), Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr hxy), rfl⟩
          have hstep : EdgeReach E x.val y.val := by
            rcases Sym2.eq_iff.mp (Quot.out_eq s(x, y)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact EdgeReach.step (by
                convert hmem using 1
                exact Prod.ext (congrArg Subtype.val h1.symm) (congrArg Subtype.val h2.symm))
            · exact (EdgeReach.step (by
                convert hmem using 1
                exact Prod.ext (congrArg Subtype.val h1.symm) (congrArg Subtype.val h2.symm))).symm
          exact hstep.trans ihw
      have hT_reach : ∀ a ∈ S, ∀ b ∈ S, EdgeReach E a b := fun a ha b hb ↦ by
        rcases hT.1 ⟨a, ha⟩ ⟨b, hb⟩ with ⟨wk⟩; exact hwk wk
      have hcopy_in : ∀ p ∈ scaledCanonicalGrid d, ∀ q ∈ (gridInflationPoints d (t + 1)).image
          (affinePt s (xCoord p) (yCoord p)),
          q ∈ S ∧ InBox (xCoord p) (yCoord p) s q := fun p hp q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
        have hb := gridInflationPoints_bounds (by omega) (by omega) hr
        have : (0 : ℝ) < 1 / ((d : ℝ) ^ (2 * (t + 1))) := by positivity
        refine ⟨hPS (by
          rw [gridInflationPoints_succ_of_one_le (t := t + 1) (by omega)]
          exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hr⟩), ?_⟩
        simp only [InBox, xCoord_affinePt, yCoord_affinePt]
        exact ⟨by nlinarith [hb.1], by nlinarith [hb.2.1],
          by nlinarith [hb.2.2.1], by nlinarith [hb.2.2.2]⟩
      have hin_sum := Finset.sum_le_sum fun p hp ↦
        calc s * ((d : ℝ) / 5 * ((t + 1 : ℕ) : ℝ))
          _ ≤ s * euclideanSteinerTree (gridInflationPoints d (t + 1)) :=
              mul_le_mul_of_nonneg_left ih hs_pos.le
          _ ≤ euclideanSteinerTree
                ((gridInflationPoints d (t + 1)).image (affinePt s (xCoord p) (yCoord p))) :=
              mul_euclideanSteinerTree_le_image_affinePt hPne hs_pos _ _
          _ ≤ (E.map fun e ↦ inBoxWt s e p).sum + 4 * s :=
              inside_box_steiner_bound (hPne.image _)
                (fun a ha b hb ↦ hT_reach a (hcopy_in p hp a ha).1 b (hcopy_in p hp b hb).1)
                hs_pos.le fun q hq ↦ (hcopy_in p hp q hq).2
      have hout := outside_boxes_steiner_bound (by omega : 3 ≤ d) (E := E) fun p hp q hq ↦ by
        rcases hPne with ⟨r₀, hr₀⟩
        exact ⟨_, _, (hcopy_in p hp _ (Finset.mem_image_of_mem _ hr₀)).2,
          (hcopy_in q hq _ (Finset.mem_image_of_mem _ hr₀)).2,
          hT_reach _ (hcopy_in p hp _ (Finset.mem_image_of_mem _ hr₀)).1
            _ (hcopy_in q hq _ (Finset.mem_image_of_mem _ hr₀)).1⟩
      change euclideanSteinerTree (scaledCanonicalGrid d) +
        ∑ p ∈ scaledCanonicalGrid d, (E.map fun e ↦ inBoxWt s e p).sum ≤
        (E.map fun e ↦ dist e.1 e.2).sum + 4 at hout
      rw [hE_sum] at hout
      rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        card_scaledCanonicalGrid (by omega)] at hin_sum
      have hd2 : ((d * d : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : ((d * d : ℕ) : ℝ) * (s * ((d : ℝ) / 5 * ((t + 1 : ℕ) : ℝ))) =
          (d : ℝ) / 5 * ((t + 1 : ℕ) : ℝ) := by dsimp [s]; field_simp
      have h2 : ((d * d : ℕ) : ℝ) * (4 * s) = 4 := by dsimp [s]; field_simp
      have hGge := euclideanSteinerTree_scaledCanonicalGrid_ge (d := d) (by omega)
      have hd40 : (40 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have ht_cast : ((t + 2 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [ht_cast]; linarith

/-! ### 4. Main Twin-Width Lower Bound (Theorem `p:mst-tww-lb`) -/

private noncomputable def diagPad (lo hi : ℝ) (R : ℕ) : Finset Point2 :=
  Finset.univ.image fun i : Fin R ↦
    let c := lo + ((i.1 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) * (hi - lo)
    mkPoint2 c c

private theorem pad_directSum {Q : Finset Point2} {d n : ℕ} {lo : ℝ}
    (hQne : Q.Nonempty) (hQle : Q.card ≤ n) (hQgp : InGeneralPosition Q)
    (hQtww : pointSetTwinWidth Q = d) (hd : 1 ≤ d)
    (hlo0 : 0 ≤ lo) (hlo1 : lo < 1)
    (hQbd : ∀ p ∈ Q, xCoord p ∈ Set.Icc (0 : ℝ) lo ∧ yCoord p ∈ Set.Icc (0 : ℝ) lo) :
    ∃ P : Finset Point2, Q ⊆ P ∧ P.card = n ∧ InGeneralPosition P ∧
      (∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      pointSetTwinWidth P = d ∧ euclideanSteinerTree Q ≤ euclideanTSP P := by
  classical
  have hQ01 : ∀ p ∈ Q, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := fun p hp ↦
    ⟨⟨(hQbd p hp).1.1, (hQbd p hp).1.2.trans hlo1.le⟩,
     ⟨(hQbd p hp).2.1, (hQbd p hp).2.2.trans hlo1.le⟩⟩
  by_cases hR : Q.card = n
  · exact ⟨Q, Finset.Subset.refl _, hR, hQgp, hQ01, hQtww,
      (euclideanSteinerTree_le_euclideanMST hQne).trans (euclideanMST_le_euclideanTSP hQne)⟩
  · set R := n - Q.card; let D := diagPad lo 1 R
    have hDbd : ∀ p ∈ D, lo < xCoord p ∧ xCoord p < 1 ∧ lo < yCoord p ∧ yCoord p < 1 ∧
        xCoord p = yCoord p := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      have h1 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) := by positivity
      have h2 : ((i.1 + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : i.1 + 1 < R + 1))
      have hd1 : 0 < 1 - lo := sub_pos.mpr hlo1
      simp only [xCoord_mkPoint2, yCoord_mkPoint2]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, trivial⟩
    have hDcard : D.card = R := by
      dsimp [D, diagPad]
      rw [Finset.card_image_of_injective _ fun i j hEq ↦ by
        have hx := congrArg xCoord hEq
        simp only [xCoord_mkPoint2, add_right_inj, mul_eq_mul_right_iff,
          ne_of_gt (sub_pos.mpr hlo1), or_false] at hx
        rw [div_left_inj₀ (by positivity : ((R + 1 : ℕ) : ℝ) ≠ 0)] at hx
        have hnat : i.1 + 1 = j.1 + 1 := by exact_mod_cast hx
        exact Fin.ext (by omega), Finset.card_fin]
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    have hdir : ∀ p ∈ Q, ∀ q ∈ D, xCoord p < xCoord q ∧ yCoord p < yCoord q := fun p hp q hq ↦
      ⟨lt_of_le_of_lt (hQbd p hp).1.2 (hDbd q hq).1,
       lt_of_le_of_lt (hQbd p hp).2.2 (hDbd q hq).2.2.1⟩
    have hDgp : InGeneralPosition D := fun p hp q hq hpq ↦
      ⟨fun hx ↦ hpq (point2_ext hx (by rw [← (hDbd p hp).2.2.2.2, ← (hDbd q hq).2.2.2.2, hx])),
       fun hy ↦ hpq (point2_ext (by rw [(hDbd p hp).2.2.2.2, (hDbd q hq).2.2.2.2, hy]) hy)⟩
    have hPgp : InGeneralPosition (Q ∪ D) := fun p hp q hq hpq ↦ by
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
      · exact hQgp p hp q hq hpq
      · exact ⟨ne_of_lt (hdir p hp q hq).1, ne_of_lt (hdir p hp q hq).2⟩
      · exact ⟨ne_of_gt (hdir q hq p hp).1, ne_of_gt (hdir q hq p hp).2⟩
      · exact hDgp p hp q hq hpq
    have hDtww : pointSetTwinWidth D ≤ 1 := pointSetTwinWidth_le_one_of_strictMono hDne
      (fun p hp q hq hx ↦ by by_contra hne; exact (hDgp p hp q hq hne).1 hx)
      (fun p hp q hq hx ↦ by rwa [← (hDbd p hp).2.2.2.2, ← (hDbd q hq).2.2.2.2])
    have hPne : (Q ∪ D).Nonempty := hQne.mono Finset.subset_union_left
    refine ⟨Q ∪ D, Finset.subset_union_left, ?_, hPgp, fun p hp ↦ ?_, le_antisymm
      ((pointSetTwinWidth_union_le_of_directSum hQne hDne hdir).trans (by omega))
      (hQtww ▸ pointSetTwinWidth_le_of_subset hPgp Finset.subset_union_left hQne),
      (euclideanSteinerTree_mono Finset.subset_union_left hPne).trans
        ((euclideanSteinerTree_le_euclideanMST hPne).trans (euclideanMST_le_euclideanTSP hPne))⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_irrefl _ (hdir p h1 p h2).1), hDcard]; omega
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hQ01 p hp
      · have hb := hDbd p hp
        exact ⟨⟨hlo0.trans hb.1.le, hb.2.1.le⟩, ⟨hlo0.trans hb.2.2.1.le, hb.2.2.2.1.le⟩⟩

private theorem pointSetTwinWidth_singleton_le_one (p : Point2) :
    pointSetTwinWidth ({p} : Finset Point2) ≤ 1 :=
  pointSetTwinWidth_le_one_of_strictMono (Finset.singleton_nonempty p)
    (fun _ h1 _ h2 _ ↦ by simp only [Finset.mem_singleton] at h1 h2; rw [h1, h2])
    (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_singleton] at h1 h2; rw [h1, h2] at h; linarith)

private theorem pointSetTwinWidth_balancedTreePoints_le_one :
    ∀ {k : ℕ}, 1 ≤ k → pointSetTwinWidth (balancedTreePoints k) ≤ 1
  | 0, hk => by omega
  | 1, _ => by rw [balancedTreePoints_one]; exact pointSetTwinWidth_singleton_le_one _
  | m + 2, _ => by
      classical
      have ih := pointSetTwinWidth_balancedTreePoints_le_one (k := m + 1) (by omega)
      have hne : (balancedTreePoints (m + 1)).Nonempty := Finset.card_pos.mp (by
        rw [card_balancedTreePoints]; have := Nat.le_self_pow (by omega : m + 1 ≠ 0) 2; omega)
      set s : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
      let rPt := mkPoint2 1 s
      let A := (balancedTreePoints (m + 1)).image (affinePt 1 1 0)
      let B := (balancedTreePoints (m + 1)).image (affinePt 1 s s)
      have heq : balancedTreePoints (m + 2) = ({rPt} ∪ A) ∪ B := by
        rw [balancedTreePoints_succ_of_one_le (by omega)]; congr 1
        · congr 1; exact Finset.image_congr fun p _ ↦ point2_ext (by simp [add_comm]) (by simp)
        · exact Finset.image_congr fun p _ ↦
            point2_ext (by simp [s, add_comm]) (by simp [s, add_comm])
      have hcast : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) = s - 1 := by
        dsimp [s]; rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_one]
      have hA_tww : pointSetTwinWidth A ≤ 1 := by rwa [pointSetTwinWidth_image_affinePt hne one_pos]
      have hB_tww : pointSetTwinWidth B ≤ 1 := by rwa [pointSetTwinWidth_image_affinePt hne one_pos]
      have hRA_tww : pointSetTwinWidth ({rPt} ∪ A) ≤ 1 := by
        let negX : Point2 → Point2 := fun p ↦ mkPoint2 (-xCoord p) (yCoord p)
        rw [← pointSetTwinWidth_image_negX ({rPt} ∪ A), Finset.image_union, Finset.union_comm]
        have hdir1 : ∀ p ∈ A.image negX, ∀ q ∈ ({rPt} : Finset Point2).image negX,
            xCoord p < xCoord q ∧ yCoord p < yCoord q := fun p hp q hq ↦ by
          rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
          rcases Finset.mem_image.mp hp' with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
          rw [Finset.mem_singleton] at hq'; subst hq'
          have hb := balancedTreePoints_bounds (m + 1) ha; simp only [Set.mem_Icc] at hb
          simp only [negX, rPt, xCoord_mkPoint2, yCoord_mkPoint2, xCoord_affinePt, yCoord_affinePt,
            one_mul, zero_add]
          exact ⟨by linarith [hb.1.1], by linarith [hb.2.2, hcast]⟩
        exact (pointSetTwinWidth_union_le_of_directSum ((hne.image _).image negX)
          ((Finset.singleton_nonempty rPt).image negX) hdir1).trans (max_le
            (by rwa [pointSetTwinWidth_image_negX])
            (by rw [pointSetTwinWidth_image_negX]; exact pointSetTwinWidth_singleton_le_one _))
      have hdir2 : ∀ p ∈ ({rPt} ∪ A), ∀ q ∈ B, xCoord p < xCoord q ∧ yCoord p < yCoord q := by
        intro p hp q hq; rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
        have hbb := balancedTreePoints_bounds (m + 1) hb; simp only [Set.mem_Icc] at hbb
        have hs2 : (2 : ℝ) ≤ s := by
          dsimp [s]; exact_mod_cast Nat.le_self_pow (by omega : m + 1 ≠ 0) 2
        rcases Finset.mem_union.mp hp with hp | hp
        · rw [Finset.mem_singleton] at hp; subst hp
          simp only [rPt, xCoord_mkPoint2, yCoord_mkPoint2,
            xCoord_affinePt, yCoord_affinePt, one_mul]
          exact ⟨by linarith [hbb.1.1], by linarith [hbb.2.1]⟩
        · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
          have hab := balancedTreePoints_bounds (m + 1) ha; simp only [Set.mem_Icc] at hab
          simp only [xCoord_affinePt, yCoord_affinePt, one_mul, zero_add]
          exact ⟨by linarith [hab.1.2, hbb.1.1, hcast], by linarith [hab.2.2, hbb.2.1, hcast]⟩
      rw [heq]
      exact (pointSetTwinWidth_union_le_of_directSum
        ((Finset.singleton_nonempty _).mono Finset.subset_union_left) (hne.image _) hdir2).trans
        (max_le hRA_tww hB_tww)

private theorem div_log_mul_log_le {d n : ℕ} {B C : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hB : (d : ℝ) ≤ B) (hC : Real.log (n : ℝ) ≤ C * Real.log (d : ℝ)) :
    (d : ℝ) / Real.log (d : ℝ) * Real.log (n : ℝ) ≤ B * C := by
  have hl : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hnn : 0 ≤ Real.log (n : ℝ) / Real.log (d : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hl.le
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul hB ((div_le_iff₀ hl).mpr hC) hnn (le_trans (by positivity) hB)

private theorem one_sub_inv_pow_bounds {d m : ℕ} (hd : 2 ≤ d) :
    0 ≤ 1 - 1 / ((d : ℝ) ^ m) ∧ 1 - 1 / ((d : ℝ) ^ m) < 1 :=
  ⟨by rw [sub_nonneg, div_le_one (by positivity)]
      exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d)),
   by linarith [show (0 : ℝ) < 1 / (d : ℝ) ^ m by positivity]⟩

/-- **Section 7.2, Theorem `p:mst-tww-lb`**: for every `d ≥ 2` and `n ≥ d ^ 2`, there exists a
general-position point set `P ⊆ [0, 1]^2` of cardinality `n` and twin-width `d` satisfying
`TSP(P) ≥ (1 / 5120) * (d / log d) * log n`. -/
theorem exists_twinWidth_euclideanTSP_ge {d n : ℕ} (hd : 2 ≤ d) (hn : d ^ 2 ≤ n) :
    ∃ P : Finset Point2, P.card = n ∧ InGeneralPosition P ∧
      (∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      pointSetTwinWidth P = d ∧
      (1 / 5120 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) * Real.log (n : ℝ) ≤ euclideanTSP P := by
  classical
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hn4 : 4 ≤ n := le_trans (by nlinarith : 4 ≤ d ^ 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hd40 : 40 ≤ d
  · set t := Nat.log (d * d) n
    have hdd1 : 1 < d * d := by nlinarith
    have ht1 : 1 ≤ t := (Nat.le_log_iff_pow_le hdd1 (by omega)).mpr (by simpa [sq] using hn)
    have hpow_le : d ^ (2 * t) ≤ n := by
      have := Nat.pow_log_le_self (d * d) (by omega : n ≠ 0)
      rwa [show (d * d) ^ t = d ^ (2 * t) from by rw [← sq, ← pow_mul]] at this
    have hlt_pow : (n : ℝ) < (d : ℝ) ^ (2 * (t + 1)) := by
      have h := Nat.lt_pow_succ_log_self hdd1 n
      exact_mod_cast (by rwa [show (d * d) ^ (t + 1) = d ^ (2 * (t + 1)) from by
        rw [← sq, ← pow_mul]] at h : n < d ^ (2 * (t + 1)))
    have hQne : (gridInflationPoints d t).Nonempty :=
      Finset.card_pos.mp (by rw [card_gridInflationPoints hd ht1]; positivity)
    rcases pad_directSum (n := n) hQne (by rw [card_gridInflationPoints hd ht1]; exact hpow_le)
        (inGeneralPosition_gridInflationPoints hd ht1)
        (pointSetTwinWidth_gridInflationPoints hd ht1)
        (by omega) (one_sub_inv_pow_bounds (m := 2 * t) hd).1
        (one_sub_inv_pow_bounds (m := 2 * t) hd).2
        (fun p hp ↦ ⟨⟨(gridInflationPoints_bounds hd ht1 hp).1,
            (gridInflationPoints_bounds hd ht1 hp).2.1⟩,
          ⟨(gridInflationPoints_bounds hd ht1 hp).2.2.1,
            (gridInflationPoints_bounds hd ht1 hp).2.2.2⟩⟩) with
      ⟨P, _, hcard, hgp, h01, htww, htsp⟩
    refine ⟨P, hcard, hgp, h01, htww, ?_⟩
    have hlogn : Real.log (n : ℝ) ≤ (4 * (t : ℝ)) * Real.log (d : ℝ) :=
      ((Real.log_lt_log hn_pos hlt_pow).le.trans_eq (Real.log_pow _ _)).trans
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * (t + 1) ≤ 4 * t)) hlogd_pos.le)
    have hmul := div_log_mul_log_le hd (by omega) le_rfl hlogn
    have hst := euclideanSteinerTree_gridInflation_ge hd40 ht1
    have : 0 ≤ (d : ℝ) * (t : ℝ) := by positivity
    rw [mul_assoc]; nlinarith
  · push Not at hd40
    by_cases hn3 : n ≤ d ^ 3
    · have hGne : (scaledCanonicalGrid d).Nonempty :=
        Finset.card_pos.mp (by rw [card_scaledCanonicalGrid (by omega)]; positivity)
      rcases pad_directSum (n := n) hGne
          (by rw [card_scaledCanonicalGrid (by omega)]; simpa [sq] using hn)
          (inGeneralPosition_scaledCanonicalGrid (by omega))
          (pointSetTwinWidth_scaledCanonicalGrid (by omega)) (by omega)
          (one_sub_inv_pow_bounds (m := 2) hd).1 (one_sub_inv_pow_bounds (m := 2) hd).2
          (fun p hp ↦ by
            have hb := scaledCanonicalGrid_bounds (by omega) hp
            have hcast : 1 / ((d * d : ℕ) : ℝ) = 1 / ((d : ℝ) ^ 2) := by push_cast; ring
            exact ⟨⟨hb.1, by linarith [hb.2.1, hcast]⟩, ⟨hb.2.2.1, by linarith [hb.2.2.2, hcast]⟩⟩)
        with ⟨P, _, hcard, hgp, h01, htww, htsp⟩
      refine ⟨P, hcard, hgp, h01, htww, ?_⟩
      have hlogn : Real.log (n : ℝ) ≤ 3 * Real.log (d : ℝ) := by
        simpa [Real.log_pow] using
          Real.log_le_log hn_pos (by exact_mod_cast hn3 : (n : ℝ) ≤ (d : ℝ) ^ 3)
      have hmul := div_log_mul_log_le hd (by omega) le_rfl hlogn
      rw [mul_assoc]; linarith [euclideanSteinerTree_scaledCanonicalGrid_ge hd]
    · push Not at hn3
      set m := n - d ^ 2; set k := Nat.log 2 (m + 1)
      have h2d2 : 2 * d ^ 2 ≤ d ^ 3 := by nlinarith
      have h4d2 : 4 ≤ d ^ 2 := by nlinarith
      have hk2 : 2 ≤ k :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 2 ≤ m + 1)
      have h2k_le : 2 ^ k - 1 ≤ m := by
        have hle : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
        omega
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (k + 2) := by
        have hlt : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1)
        exact_mod_cast (by rw [pow_succ]; omega : n < 2 ^ (k + 2))
      set s : ℝ := 1 / (4 * ((2 ^ k : ℕ) : ℝ)); have hs_pos : 0 < s := by positivity
      let Q₁ := (scaledCanonicalGrid d).image (affinePt (1 / 4) 0 0)
      let Q₂ := (balancedTreePoints k).image (affinePt s (1 / 2) (1 / 2))
      have hGne : (scaledCanonicalGrid d).Nonempty :=
        Finset.card_pos.mp (by rw [card_scaledCanonicalGrid (by omega)]; positivity)
      have hB2 : 2 ≤ (balancedTreePoints k).card := by
        rw [card_balancedTreePoints]; have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
        norm_num at this; omega
      have hBne : (balancedTreePoints k).Nonempty := Finset.card_pos.mp (by omega)
      have hQ₁bd : ∀ p ∈ Q₁, xCoord p ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
          yCoord p ∈ Set.Icc (0 : ℝ) (1 / 4) := fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
        have hb := scaledCanonicalGrid_bounds (by omega) hg
        have : (0 : ℝ) < 1 / ((d * d : ℕ) : ℝ) := by positivity
        simp only [xCoord_affinePt, yCoord_affinePt, Set.mem_Icc]
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2.1]⟩,
          ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩⟩
      have hQ₂bd : ∀ p ∈ Q₂, xCoord p ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∧
          yCoord p ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
        have hbb := balancedTreePoints_bounds k hb; simp only [Set.mem_Icc] at hbb
        have hsub : ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        have hsm : s * ((2 ^ k : ℕ) : ℝ) = 1 / 4 := by dsimp [s]; field_simp
        have hxle : s * xCoord b ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left (hbb.1.2.trans hsub) hs_pos.le).trans_eq hsm
        have hyle : s * yCoord b ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left (hbb.2.2.trans hsub) hs_pos.le).trans_eq hsm
        simp only [xCoord_affinePt, yCoord_affinePt, Set.mem_Icc]
        exact ⟨⟨by nlinarith [hbb.1.1], by linarith⟩, ⟨by nlinarith [hbb.2.1], by linarith⟩⟩
      have hdir : ∀ p ∈ Q₁, ∀ q ∈ Q₂, xCoord p < xCoord q ∧ yCoord p < yCoord q := fun p hp q hq ↦
        ⟨by linarith [(hQ₁bd p hp).1.2, (hQ₂bd q hq).1.1],
         by linarith [(hQ₁bd p hp).2.2, (hQ₂bd q hq).2.1]⟩
      have hQgp : InGeneralPosition (Q₁ ∪ Q₂) := fun p hp q hq hpq ↦ by
        rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
        · exact inGeneralPosition_affinePt (by norm_num) _ _
            (inGeneralPosition_scaledCanonicalGrid (by omega)) p hp q hq hpq
        · exact ⟨ne_of_lt (hdir p hp q hq).1, ne_of_lt (hdir p hp q hq).2⟩
        · exact ⟨ne_of_gt (hdir q hq p hp).1, ne_of_gt (hdir q hq p hp).2⟩
        · exact inGeneralPosition_affinePt (ne_of_gt hs_pos) _ _
            (inGeneralPosition_balancedTreePoints k) p hp q hq hpq
      have hQ₁tww : pointSetTwinWidth Q₁ = d := by
        rw [pointSetTwinWidth_image_affinePt hGne (by norm_num),
          pointSetTwinWidth_scaledCanonicalGrid (by omega)]
      have hQ₂tww : pointSetTwinWidth Q₂ ≤ 1 := by
        rw [pointSetTwinWidth_image_affinePt hBne hs_pos]
        exact pointSetTwinWidth_balancedTreePoints_le_one (by omega)
      have hQtww : pointSetTwinWidth (Q₁ ∪ Q₂) = d := le_antisymm
        ((pointSetTwinWidth_union_le_of_directSum (hGne.image _) (hBne.image _) hdir).trans
          (max_le hQ₁tww.le (hQ₂tww.trans (by omega))))
        (hQ₁tww ▸ pointSetTwinWidth_le_of_subset hQgp Finset.subset_union_left (hGne.image _))
      have hQcard : (Q₁ ∪ Q₂).card ≤ n := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦
            lt_irrefl _ (hdir p h1 p h2).1),
          Finset.card_image_of_injective _ (affinePt_injective (by norm_num) _ _),
          Finset.card_image_of_injective _ (affinePt_injective (ne_of_gt hs_pos) _ _),
          card_scaledCanonicalGrid (by omega), card_balancedTreePoints]
        have : d * d = d ^ 2 := (sq d).symm; omega
      rcases pad_directSum (n := n) (lo := 3 / 4) ((hGne.image _).mono Finset.subset_union_left)
          hQcard hQgp hQtww (by omega) (by norm_num) (by norm_num) (fun p hp ↦ by
            rcases Finset.mem_union.mp hp with hp | hp
            · exact ⟨⟨(hQ₁bd p hp).1.1, by linarith [(hQ₁bd p hp).1.2]⟩,
                ⟨(hQ₁bd p hp).2.1, by linarith [(hQ₁bd p hp).2.2]⟩⟩
            · exact ⟨⟨by linarith [(hQ₂bd p hp).1.1], (hQ₂bd p hp).1.2⟩,
                ⟨by linarith [(hQ₂bd p hp).2.1], (hQ₂bd p hp).2.2⟩⟩) with
        ⟨P, _, hcard, hgp, h01, htww, htsp⟩
      refine ⟨P, hcard, hgp, h01, htww, ?_⟩
      have hst_Q₂ : (1 / 32 : ℝ) * (k : ℝ) ≤ euclideanSteinerTree Q₂ := by
        have hpow_eq : ((2 ^ k : ℕ) : ℝ) = 4 * ((2 ^ (k - 2) : ℕ) : ℝ) := by
          exact_mod_cast (by
            have h1 : k = (k - 2) + 2 := by omega
            conv_lhs => rw [h1, pow_add]
            exact mul_comm _ _ : 2 ^ k = 4 * 2 ^ (k - 2))
        have hs_mul : s * ((1 / 2 : ℝ) * ((k : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ))) =
            (1 / 32 : ℝ) * (k : ℝ) := by
          have : ((2 ^ (k - 2) : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp [s]; rw [hpow_eq]; field_simp; ring
        calc (1 / 32 : ℝ) * (k : ℝ)
          _ = s * ((1 / 2 : ℝ) * ((k : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ))) := hs_mul.symm
          _ ≤ s * ((1 / 2 : ℝ) * nearestNeighborSum (balancedTreePoints k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (nearestNeighborSum_balancedTreePoints_ge hk2) (by norm_num)) hs_pos.le
          _ ≤ s * euclideanSteinerTree (balancedTreePoints k) :=
              mul_le_mul_of_nonneg_left
                (half_nearestNeighborSum_le_euclideanSteinerTree hB2) hs_pos.le
          _ ≤ euclideanSteinerTree Q₂ := mul_euclideanSteinerTree_le_image_affinePt hBne hs_pos _ _
      have hQ₂_le : euclideanSteinerTree Q₂ ≤ euclideanSteinerTree (Q₁ ∪ Q₂) :=
        euclideanSteinerTree_mono Finset.subset_union_right
          ((hGne.image _).mono Finset.subset_union_left)
      have hlogn : Real.log (n : ℝ) ≤ (2 * (k : ℝ)) * Real.log (d : ℝ) :=
        ((Real.log_lt_log hn_pos hn_lt).le.trans_eq (Real.log_pow _ _)).trans
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 2 ≤ 2 * k))
            (Real.log_pos (by norm_num)).le).trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
              (by positivity)))
      have hmul := div_log_mul_log_le (B := 40) hd (by omega)
        (by exact_mod_cast (by omega : d ≤ 40)) hlogn
      rw [mul_assoc]; linarith

end Papers.arxiv_2310_04236
