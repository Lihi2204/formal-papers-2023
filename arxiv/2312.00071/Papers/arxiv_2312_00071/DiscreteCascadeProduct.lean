module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.PositiveHopfieldOverlapBridge

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product-Measure Cascade Factorizations and Spherical Integrability

Under standard Lean axioms, this module provides the shared `Measure.pi` cascade factorization
lemmas (`discreteZetaSeq_pi_prod`, `discreteZetaIntegrable_pi_prod`, `discretePhiOpIter_pi_single`,
`discretePhiIntegrable_pi_single`, `integral_eval_pi`) and finite-dimensional spherical Gibbs
integrability (`discreteZSph_integrable`) used by both the binary hypercube and spherical Lagrange
overlap bridges in Section 3.1.2 of Stojnic (`arXiv:2312.00071v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma snoc_coord {k n : ℕ} (w : Fin k → Fin n → ℝ) (v : Fin n → ℝ) (j : Fin n) :
    (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j) =
      Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ w i j) (v j) := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

lemma discreteZetaSeq_pi_prod {n : ℕ} :
    ∀ {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      (m_seq : Fin (k + 1) → ℝ) (Z_j : Fin n → (Fin k → ℝ) → ℝ),
      (∀ j w, 0 ≤ Z_j j w) →
      discreteZetaSeq (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν i) m_seq
          (fun w ↦ ∏ j : Fin n, Z_j j (fun i ↦ w i j)) =
        ∏ j : Fin n, discreteZetaSeq ν m_seq (Z_j j)
  | 0, _, _, _, Z_j, _ => by
      rw [discreteZetaSeq_zero]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [discreteZetaSeq_zero]; exact congrArg (Z_j j) (Subsingleton.elim _ _)
  | k + 1, ν, _, m_seq, Z_j, hZ => by
      rw [discreteZetaSeq_succ]
      let ν' (i : Fin k) := ν i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      let f (j : Fin n) (x : ℝ) := (discreteZetaSeq ν' m' fun wj ↦ Z_j j (Fin.snoc wj x)) ^ e
      have hpt (v : Fin n → ℝ) :
          (discreteZetaSeq (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν' i) m'
            (fun w : Fin k → Fin n → ℝ ↦
              ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j))) ^ e =
          ∏ j, f j (v j) := by
        have hrew : (fun w : Fin k → Fin n → ℝ ↦
            ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j)) = fun w ↦
            ∏ j, (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j (fun i ↦ w i j) :=
          funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ by rw [snoc_coord]
        have hsub := discreteZetaSeq_pi_prod ν' m'
          (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) (fun j _ ↦ hZ j _)
        rw [hrew, hsub]
        exact finset_prod_rpow Finset.univ _
          (fun j _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ hZ j _) e
      rw [show (fun v : Fin n → ℝ ↦ _) = fun v ↦ ∏ j, f j (v j) from funext hpt,
        MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ ν (Fin.last k)) f]
      exact Finset.prod_congr rfl fun j _ ↦ (discreteZetaSeq_succ ν m_seq (Z_j j)).symm

lemma discreteZetaIntegrable_pi_prod {n : ℕ} :
    ∀ {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      (m_seq : Fin (k + 1) → ℝ) (Z_j : Fin n → (Fin k → ℝ) → ℝ),
      (∀ j w, 0 ≤ Z_j j w) → (∀ j, DiscreteZetaIntegrable ν m_seq (Z_j j)) →
      DiscreteZetaIntegrable (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν i) m_seq
        (fun w ↦ ∏ j : Fin n, Z_j j (fun i ↦ w i j))
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, ν, _, m_seq, Z_j, hZ, hint => by
      let ν' (i : Fin k) := ν i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      refine ⟨fun v ↦ ?_, ?_⟩
      · simp_rw [snoc_coord]
        exact discreteZetaIntegrable_pi_prod ν' m' (fun j w ↦ Z_j j (Fin.snoc w (v j)))
          (fun j _ ↦ hZ j _) (fun j ↦ (hint j).1 (v j))
      · have hpt (v : Fin n → ℝ) :
            (discreteZetaSeq (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν' i) m'
              (fun w : Fin k → Fin n → ℝ ↦
                ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j))) ^ e =
            ∏ j, (discreteZetaSeq ν' m' (fun wj ↦ Z_j j (Fin.snoc wj (v j)))) ^ e := by
          have hrew : (fun w : Fin k → Fin n → ℝ ↦
              ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j)) = fun w ↦
              ∏ j, (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j (fun i ↦ w i j) :=
            funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ by rw [snoc_coord]
          have hsub := discreteZetaSeq_pi_prod ν' m'
            (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) (fun j _ ↦ hZ j _)
          rw [hrew, hsub]
          exact finset_prod_rpow Finset.univ _
            (fun j _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ hZ j _) e
        exact (Integrable.fintype_prod fun j ↦ (hint j).2).congr
          (ae_of_all _ fun v ↦ (hpt v).symm)

lemma discretePhiOpIter_pi_single {n : ℕ} :
    ∀ {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      (m_seq : Fin (k + 1) → ℝ) (Z_j : Fin n → (Fin k → ℝ) → ℝ) (j₀ : Fin n)
      (F₀ : (Fin k → ℝ) → ℝ),
      (∀ j w, 0 < Z_j j w) → (∀ j, DiscreteZetaIntegrable ν m_seq (Z_j j)) →
      discretePhiOpIter (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν i) m_seq
          (fun w ↦ ∏ j : Fin n, Z_j j (fun i ↦ w i j)) (fun w ↦ F₀ (fun i ↦ w i j₀)) =
        discretePhiOpIter ν m_seq (Z_j j₀) F₀
  | 0, _, _, _, _, _, F₀, _, _ => by
      rw [discretePhiOpIter_zero, discretePhiOpIter_zero]
      exact congrArg F₀ (Subsingleton.elim _ _)
  | k + 1, ν, _, m_seq, Z_j, j₀, F₀, hZ, hint => by
      rw [discretePhiOpIter_succ, discretePhiOp_def, discretePhiOpIter_succ, discretePhiOp_def]
      let ν' (i : Fin k) := ν i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      let wj (j : Fin n) (x : ℝ) := (discreteZetaSeq ν' m' (fun w₁ ↦ Z_j j (Fin.snoc w₁ x))) ^ e /
        discreteZetaSeq ν m_seq (Z_j j)
      let phi₀ (x : ℝ) := discretePhiOpIter ν' m'
        (fun w₁ ↦ Z_j j₀ (Fin.snoc w₁ x)) (fun w₁ ↦ F₀ (Fin.snoc w₁ x))
      let f (j : Fin n) (x : ℝ) := if j = j₀ then wj j x * phi₀ x else wj j x
      have hden := discreteZetaSeq_pi_prod ν m_seq Z_j (fun j w ↦ (hZ j w).le)
      have hpt (v : Fin n → ℝ) :
          ((discreteZetaSeq (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν' i) m'
              (fun w : Fin k → Fin n → ℝ ↦
                ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j))) ^ e /
            discreteZetaSeq (fun i ↦ Measure.pi fun _ : Fin n ↦ ν i) m_seq
              (fun w ↦ ∏ j, Z_j j (fun i ↦ w i j))) *
            discretePhiOpIter (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν' i) m'
              (fun w : Fin k → Fin n → ℝ ↦
                ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j))
              (fun w : Fin k → Fin n → ℝ ↦
                F₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j₀)) =
          ∏ j, f j (v j) := by
        have hZrew : (fun w : Fin k → Fin n → ℝ ↦
            ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j)) = fun w ↦
            ∏ j, (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j (fun i ↦ w i j) :=
          funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ by rw [snoc_coord]
        have hFrew : (fun w : Fin k → Fin n → ℝ ↦
            F₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j₀)) = fun w ↦
            (fun wj ↦ F₀ (Fin.snoc wj (v j₀))) (fun i ↦ w i j₀) :=
          funext fun w ↦ by rw [snoc_coord]
        have hZsub := discreteZetaSeq_pi_prod ν' m'
          (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) (fun j _ ↦ (hZ j _).le)
        have hPsub := discretePhiOpIter_pi_single ν' m'
          (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j₀
          (fun wj ↦ F₀ (Fin.snoc wj (v j₀))) (fun j _ ↦ hZ j _) (fun j ↦ (hint j).1 (v j))
        rw [hZrew, hFrew, hZsub, hPsub, hden, finset_prod_rpow Finset.univ _
            (fun j _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ (hZ j _).le) e,
          ← Finset.prod_div_distrib]
        have hl := Finset.mul_prod_erase Finset.univ (fun j ↦ wj j (v j)) (Finset.mem_univ j₀)
        have hr := Finset.mul_prod_erase Finset.univ (fun j ↦ f j (v j)) (Finset.mem_univ j₀)
        have her : ∏ j ∈ Finset.univ.erase j₀, f j (v j) =
            ∏ j ∈ Finset.univ.erase j₀, wj j (v j) :=
          Finset.prod_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
        simp only [f, ite_true] at hr; rw [her] at hr; rw [← hr, mul_right_comm, hl]
      rw [show (fun v : Fin n → ℝ ↦ _) = fun v ↦ ∏ j, f j (v j) from funext hpt,
        MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ ν (Fin.last k)) f]
      refine (Finset.prod_eq_single j₀ (fun j _ hj ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans ?_
      · simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        simpa [wj, discretePhiOp_def, mul_one] using
          discretePhiOp_one ν m_seq (Z_j j) (discreteZetaSeq_pos ν m_seq (hZ j) (hint j)).ne'
      · simp only [f, ite_true]; rfl

lemma discretePhiIntegrable_pi_single {n : ℕ} :
    ∀ {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      (m_seq : Fin (k + 1) → ℝ) (Z_j : Fin n → (Fin k → ℝ) → ℝ) (j₀ : Fin n)
      (F₀ : (Fin k → ℝ) → ℝ),
      (∀ j w, 0 < Z_j j w) → (∀ j, DiscreteZetaIntegrable ν m_seq (Z_j j)) →
      DiscretePhiIntegrable ν m_seq (Z_j j₀) F₀ →
      DiscretePhiIntegrable (fun i : Fin k ↦ Measure.pi fun _ : Fin n ↦ ν i) m_seq
        (fun w ↦ ∏ j : Fin n, Z_j j (fun i ↦ w i j)) (fun w ↦ F₀ (fun i ↦ w i j₀))
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, ν, _, m_seq, Z_j, j₀, F₀, hZ, hint, hF => by
      let ν' (i : Fin k) := ν i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      let wj (j : Fin n) (x : ℝ) := (discreteZetaSeq ν' m' (fun w₁ ↦ Z_j j (Fin.snoc w₁ x))) ^ e /
        discreteZetaSeq ν m_seq (Z_j j)
      let phi₀ (x : ℝ) := discretePhiOpIter ν' m'
        (fun w₁ ↦ Z_j j₀ (Fin.snoc w₁ x)) (fun w₁ ↦ F₀ (Fin.snoc w₁ x))
      let f (j : Fin n) (x : ℝ) := if j = j₀ then wj j x * phi₀ x else wj j x
      have hden := discreteZetaSeq_pi_prod ν m_seq Z_j (fun j w ↦ (hZ j w).le)
      have hf_int (j : Fin n) : Integrable (f j) (ν (Fin.last k)) := by
        by_cases hj : j = j₀
        · subst hj; simpa [f, wj, phi₀] using hF.2
        · simpa [f, hj] using (hint j).2.div_const (discreteZetaSeq ν m_seq (Z_j j))
      refine ⟨fun v ↦ ?_, (Integrable.fintype_prod hf_int).congr (ae_of_all _ fun v ↦ ?_)⟩
      · have hZrew : (fun w : Fin k → Fin n → ℝ ↦
            ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j)) = fun w ↦
            ∏ j, (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j (fun i ↦ w i j) :=
          funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ by rw [snoc_coord]
        have hFrew : (fun w : Fin k → Fin n → ℝ ↦
            F₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j₀)) = fun w ↦
            (fun wj ↦ F₀ (Fin.snoc wj (v j₀))) (fun i ↦ w i j₀) :=
          funext fun w ↦ by rw [snoc_coord]
        rw [hZrew, hFrew]
        exact discretePhiIntegrable_pi_single ν' m' (fun j w₁ ↦ Z_j j (Fin.snoc w₁ (v j))) j₀
          (fun w₁ ↦ F₀ (Fin.snoc w₁ (v j₀))) (fun j _ ↦ hZ j _) (fun j ↦ (hint j).1 (v j))
          (hF.1 (v j₀))
      · dsimp only
        have hZrew : (fun w : Fin k → Fin n → ℝ ↦
            ∏ j, Z_j j (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j)) = fun w ↦
            ∏ j, (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j (fun i ↦ w i j) :=
          funext fun w ↦ Finset.prod_congr rfl fun j _ ↦ by rw [snoc_coord]
        have hFrew : (fun w : Fin k → Fin n → ℝ ↦
            F₀ (fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v i j₀)) = fun w ↦
            (fun wj ↦ F₀ (Fin.snoc wj (v j₀))) (fun i ↦ w i j₀) :=
          funext fun w ↦ by rw [snoc_coord]
        have hZsub := discreteZetaSeq_pi_prod ν' m'
          (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) (fun j _ ↦ (hZ j _).le)
        have hPsub := discretePhiOpIter_pi_single ν' m'
          (fun j wj ↦ Z_j j (Fin.snoc wj (v j))) j₀
          (fun wj ↦ F₀ (Fin.snoc wj (v j₀))) (fun j _ ↦ hZ j _) (fun j ↦ (hint j).1 (v j))
        rw [hZrew, hFrew, hZsub, hPsub, hden, finset_prod_rpow Finset.univ _
            (fun j _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ (hZ j _).le) e,
          ← Finset.prod_div_distrib]
        have hl := Finset.mul_prod_erase Finset.univ (fun j ↦ wj j (v j)) (Finset.mem_univ j₀)
        have hr := Finset.mul_prod_erase Finset.univ (fun j ↦ f j (v j)) (Finset.mem_univ j₀)
        have her : ∏ j ∈ Finset.univ.erase j₀, f j (v j) =
            ∏ j ∈ Finset.univ.erase j₀, wj j (v j) :=
          Finset.prod_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
        simp only [f, ite_true] at hr; rw [her] at hr; rw [← hr, mul_right_comm, hl]

lemma discretePhiOpIter_const_mul {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) (m_seq : Fin (k + 1) → ℝ) (Z : (Fin k → Ω) → ℝ)
      (a : ℝ) (F : (Fin k → Ω) → ℝ),
      discretePhiOpIter μ m_seq Z (fun w ↦ a * F w) = a * discretePhiOpIter μ m_seq Z F
  | 0, _, _, _, _, _ => by rw [discretePhiOpIter_zero, discretePhiOpIter_zero]
  | _ + 1, μ, m_seq, _, a, _ => by
      rw [discretePhiOpIter_succ, discretePhiOpIter_succ, discretePhiOp_def, discretePhiOp_def]
      simp_rw [discretePhiOpIter_const_mul (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc) _ a,
        mul_left_comm _ a, integral_const_mul]

lemma integral_eval_pi {m : ℕ} {μ1 : Measure ℝ} [IsProbabilityMeasure μ1]
    {g : ℝ → ℝ} (hg : Integrable g μ1) (i₀ : Fin m) :
    Integrable (fun u : Fin m → ℝ ↦ g (u i₀)) (Measure.pi fun _ : Fin m ↦ μ1) ∧
      ∫ u : Fin m → ℝ, g (u i₀) ∂(Measure.pi fun _ : Fin m ↦ μ1) = ∫ x : ℝ, g x ∂μ1 := by
  let f : Fin m → ℝ → ℝ := fun i x ↦ if i = i₀ then g x else 1
  have hf_eq (u : Fin m → ℝ) : (∏ i : Fin m, f i (u i)) = g (u i₀) := by simp [f]
  have hf_int (i : Fin m) : Integrable (f i) μ1 := by by_cases hi : i = i₀ <;> simp [f, hi, hg]
  refine ⟨(Integrable.fintype_prod hf_int).congr (ae_of_all _ hf_eq), ?_⟩
  simp_rw [← hf_eq, MeasureTheory.integral_fintype_prod_eq_prod]
  refine (Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [f, hi])
    (fun h ↦ (h (Finset.mem_univ i₀)).elim)).trans (by simp [f])

private lemma discreteZetaIntegrable_mono {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (m_seq : Fin (k + 1) → ℝ) (_ : ∀ i, 0 < m_seq i) {Z₁ Z₂ : (Fin k → Ω) → ℝ}
      (_ : Measurable Z₁) (_ : ∀ w, 0 ≤ Z₁ w) (_ : ∀ w, Z₁ w ≤ Z₂ w),
      DiscreteZetaIntegrable μ m_seq Z₂ →
      DiscreteZetaIntegrable μ m_seq Z₁ ∧ discreteZetaSeq μ m_seq Z₁ ≤ discreteZetaSeq μ m_seq Z₂
  | 0, _, _, _, _, _, _, _, _, hle, _ => ⟨trivial, hle _⟩
  | k + 1, μ, _, m_seq, hm, Z₁, Z₂, hZm, hZnn, hle, hint₂ => by
      let μ' (i : Fin k) := μ i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      have ih (v : Ω) := discreteZetaIntegrable_mono μ' m' (fun i ↦ hm i.castSucc)
        (hZm.comp (measurable_snoc_const v)) (fun _ ↦ hZnn _) (fun _ ↦ hle _) (hint₂.1 v)
      have hdom (v : Ω) : (discreteZetaSeq μ' m' fun w ↦ Z₁ (Fin.snoc w v)) ^ e ≤
          (discreteZetaSeq μ' m' fun w ↦ Z₂ (Fin.snoc w v)) ^ e :=
        Real.rpow_le_rpow (discreteZetaSeq_nonneg _ _ fun _ ↦ hZnn _) (ih v).2
          (div_pos (hm _) (hm _)).le
      have hm_l : AEStronglyMeasurable (fun v : Ω ↦
          (discreteZetaSeq μ' m' fun w ↦ Z₁ (Fin.snoc w v)) ^ e) (μ (Fin.last k)) :=
        ((measurable_discreteZetaSeq_param μ' m' (Z := fun v w ↦ Z₁ (Fin.snoc w v))
          (hZm.comp measurable_snoc_pair)).pow_const e).aestronglyMeasurable
      have hint_l : Integrable (fun v : Ω ↦
          (discreteZetaSeq μ' m' fun w ↦ Z₁ (Fin.snoc w v)) ^ e) (μ (Fin.last k)) :=
        hint₂.2.mono' hm_l (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
            (discreteZetaSeq_nonneg _ _ fun _ ↦ hZnn _) _)]
          exact hdom v)
      exact ⟨⟨fun v ↦ (ih v).1, hint_l⟩, integral_mono hint_l hint₂.2 hdom⟩

private lemma discreteZetaIntegrable_const_mul {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (m_seq : Fin (k + 1) → ℝ) (_ : ∀ i, 0 < m_seq i) {C₀ : ℝ} (_ : 0 ≤ C₀)
      {Z : (Fin k → Ω) → ℝ} (_ : ∀ w, 0 ≤ Z w), DiscreteZetaIntegrable μ m_seq Z →
      DiscreteZetaIntegrable μ m_seq (fun w ↦ C₀ * Z w) ∧
        discreteZetaSeq μ m_seq (fun w ↦ C₀ * Z w) =
          C₀ ^ (m_seq (Fin.last k) / m_seq 0) * discreteZetaSeq μ m_seq Z
  | 0, _, _, m_seq, hm, _, _, _, _, _ =>
      ⟨trivial, by simp [discreteZetaSeq_zero, div_self (hm 0).ne']⟩
  | k + 1, μ, _, m_seq, hm, C₀, hC, Z, hZ, hint => by
      let μ' (i : Fin k) := μ i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      have ih (v : Ω) := discreteZetaIntegrable_const_mul μ' m' (fun i ↦ hm i.castSucc) hC
        (fun _ ↦ hZ _) (hint.1 v)
      have he : (m' (Fin.last k) / m' 0) * e = m_seq (Fin.last (k + 1)) / m_seq 0 := by
        dsimp only [m', e]; rw [Fin.castSucc_zero]; field_simp [(hm _).ne']
      have hpt (v : Ω) : (discreteZetaSeq μ' m' fun w ↦ C₀ * Z (Fin.snoc w v)) ^ e =
          C₀ ^ (m_seq (Fin.last (k + 1)) / m_seq 0) *
            (discreteZetaSeq μ' m' fun w ↦ Z (Fin.snoc w v)) ^ e := by
        rw [(ih v).2, Real.mul_rpow (Real.rpow_nonneg hC _)
          (discreteZetaSeq_nonneg _ _ fun _ ↦ hZ _), ← Real.rpow_mul hC, he]
      refine ⟨⟨fun v ↦ (ih v).1, (hint.2.const_mul _).congr (ae_of_all _ fun v ↦ (hpt v).symm)⟩,
        ?_⟩
      rw [discreteZetaSeq_succ, discreteZetaSeq_succ]
      exact (integral_congr_ae (ae_of_all _ hpt)).trans (integral_const_mul _ _)

private lemma discreteZetaIntegrable_exp_prod_1d :
    ∀ {k : ℕ} (m_seq : Fin (k + 1) → ℝ) (_ : ∀ i, 0 < m_seq i) (B : Fin k → ℝ),
      DiscreteZetaIntegrable (fun _ : Fin k ↦ gaussianReal 0 1) m_seq
        (fun w ↦ ∏ l : Fin k, Real.exp (B l * |w l|))
  | 0, _, _, _ => trivial
  | k + 1, m_seq, hm, B => by
      let m' (i : Fin (k + 1)) := m_seq i.castSucc; let B' (l : Fin k) := B l.castSucc
      have ih := discreteZetaIntegrable_exp_prod_1d m' (fun i ↦ hm i.castSucc) B'
      let r_k := m' (Fin.last k) / m' 0
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      have hrew (v : ℝ) : (fun w : Fin k → ℝ ↦
            ∏ l, Real.exp (B l * |Fin.snoc (α := fun _ ↦ ℝ) w v l|)) =
          fun w ↦ Real.exp (B (Fin.last k) * |v|) * ∏ l : Fin k, Real.exp (B' l * |w l|) :=
        funext fun w ↦ by rw [Fin.prod_univ_castSucc, mul_comm]; simp [B']
      have hsub (v : ℝ) := discreteZetaIntegrable_const_mul (fun _ : Fin k ↦ gaussianReal 0 1)
        m' (fun i ↦ hm i.castSucc) (Real.exp_pos _).le
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) ih
        (C₀ := Real.exp (B (Fin.last k) * |v|))
      let K := discreteZetaSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
        (fun w ↦ ∏ l : Fin k, Real.exp (B' l * |w l|))
      have hK : 0 ≤ K := discreteZetaSeq_nonneg _ _ fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hpt (v : ℝ) : (discreteZetaSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
            (fun w : Fin k → ℝ ↦ ∏ l, Real.exp (B l * |Fin.snoc (α := fun _ ↦ ℝ) w v l|))) ^ e =
          Real.exp ((r_k * e * B (Fin.last k)) * |v|) * K ^ e := by
        rw [hrew v, (hsub v).2, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _) hK,
          ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      exact ⟨fun v ↦ by simpa only [hrew v] using (hsub v).1,
        ((integrable_exp_mul_abs_gaussianReal (r_k * e * B (Fin.last k))).mul_const (K ^ e)).congr
          (ae_of_all _ fun v ↦ (hpt v).symm)⟩

private lemma discreteZSph_le_exp_prod {d m l₂ : ℕ} (hl₂ : 0 < l₂)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (d + 1) → ℝ) (β s : ℝ) :
    ∃ (C₀ : ℝ) (B : Fin (d + 1) → Fin m → ℝ), 0 ≤ C₀ ∧ (∀ k i, 0 ≤ B k i) ∧
      ∀ u : Fin (d + 1) → Fin m → ℝ,
        discreteZSph y_set b u β s ≤
          C₀ * ∏ k : Fin (d + 1), ∏ i : Fin m, Real.exp (B k i * |u k i|) := by
  let M (i : Fin m) := Finset.univ.sup' ⟨⟨0, hl₂⟩, Finset.mem_univ _⟩ (fun i₂ ↦ |y_set i₂ i|)
  have hM (i₂ : Fin l₂) (i : Fin m) : |y_set i₂ i| ≤ M i :=
    Finset.le_sup' (fun j₂ ↦ |y_set j₂ i|) (Finset.mem_univ i₂)
  let B (k : Fin (d + 1)) (i : Fin m) := |s| * (|β| * M i * |b k|)
  have hB k i : 0 ≤ B k i := mul_nonneg (abs_nonneg s) (mul_nonneg (mul_nonneg (abs_nonneg β)
    (le_trans (abs_nonneg _) (hM ⟨0, hl₂⟩ i))) (abs_nonneg _))
  refine ⟨max ((l₂ : ℝ) ^ s) 1, B, le_trans zero_le_one (le_max_right _ _), hB, fun u ↦ ?_⟩
  let E : ℝ := ∑ k : Fin (d + 1), ∑ i : Fin m, (|β| * M i * |b k|) * |u k i|
  have hD (i₂ : Fin l₂) : |β * discreteD0Sph (y_set i₂) b u| ≤ E := by
    rw [discreteD0Sph_def, abs_mul]
    calc |β| * |∑ i : Fin m, y_set i₂ i * ∑ k : Fin (d + 1), b k * u k i|
        ≤ |β| * ∑ i : Fin m, |y_set i₂ i| * ∑ k : Fin (d + 1), |b k| * |u k i| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg β)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) (abs_nonneg _)
      _ ≤ E := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          simp_rw [← mul_assoc]; gcongr; exact hM i₂ i
  have hprod : Real.exp (|s| * E) =
      ∏ k : Fin (d + 1), ∏ i : Fin m, Real.exp (B k i * |u k i|) := by
    simp only [E, B, Finset.mul_sum, Real.exp_sum, mul_assoc]
  rw [discreteZSph_def, ← hprod]
  rcases le_total 0 s with hs | hs
  · have hC_hi : discreteCSph y_set b u β ≤ (l₂ : ℝ) * Real.exp E := by
      rw [discreteCSph_def]; simp only [discreteASph_def]
      exact (Finset.sum_le_sum fun i₂ _ ↦ Real.exp_le_exp.mpr
        (le_trans (le_abs_self _) (hD i₂))).trans_eq (by simp)
    calc (discreteCSph y_set b u β) ^ s
        ≤ ((l₂ : ℝ) * Real.exp E) ^ s :=
          Real.rpow_le_rpow (discreteCSph_pos hl₂ _ _ _ _).le hC_hi hs
      _ = (l₂ : ℝ) ^ s * Real.exp (|s| * E) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
            abs_of_nonneg hs]; ring_nf
      _ ≤ max ((l₂ : ℝ) ^ s) 1 * Real.exp (|s| * E) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hC_lo : Real.exp (-E) ≤ discreteCSph y_set b u β := by
      rw [discreteCSph_def]; simp only [discreteASph_def]
      refine (Real.exp_le_exp.mpr (neg_le_of_abs_le (hD ⟨0, hl₂⟩))).trans ?_
      exact Finset.single_le_sum (fun i₂ _ ↦ (Real.exp_pos (β * discreteD0Sph (y_set i₂) b u)).le)
        (Finset.mem_univ (⟨0, hl₂⟩ : Fin l₂))
    calc (discreteCSph y_set b u β) ^ s
        ≤ (Real.exp (-E)) ^ s := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hC_lo hs
      _ = 1 * Real.exp (|s| * E) := by
          rw [← Real.exp_mul, abs_of_nonpos hs, one_mul]; ring_nf
      _ ≤ max ((l₂ : ℝ) ^ s) 1 * Real.exp (|s| * E) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

lemma discreteZSph_integrable {k₁ r_out m l₂ : ℕ} (hl₂ : 0 < l₂)
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (hm_in : ∀ k, 0 < m_in k) (hm_out : ∀ i, 0 < m_out i)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) :
    (∀ (u_out : Fin m → ℝ) (v_out : Fin r_out → Fin m → ℝ),
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
        (fun v_in ↦ discreteZSph y_set b (Fin.snoc (Fin.append v_in v_out) u_out) β s)) ∧
    (∀ u_out : Fin m → ℝ,
      DiscreteZetaIntegrable (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        m_out (fun v_out ↦ discreteZetaSeq
          (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
          (fun v_in ↦ discreteZSph y_set b (Fin.snoc (Fin.append v_in v_out) u_out) β s))) := by
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  obtain ⟨C₀, B, hC₀, _, hbd⟩ := discreteZSph_le_exp_prod hl₂ y_set b β s
  let r_in : ℝ := m_in (Fin.last k₁) / m_in 0
  let B_in (i : Fin m) (l : Fin k₁) := B (Fin.castAdd r_out l).castSucc i
  let B_out (i : Fin m) (l : Fin r_out) := B (Fin.natAdd k₁ l).castSucc i
  let E_in (v_in : Fin k₁ → Fin m → ℝ) :=
    ∏ i : Fin m, ∏ l : Fin k₁, Real.exp (B_in i l * |v_in l i|)
  have hE_nn (v_in) : 0 ≤ E_in v_in :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hint_in_prod : DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ μm) m_in E_in :=
    discreteZetaIntegrable_pi_prod (fun _ ↦ gaussianReal 0 1) m_in
      (fun i w ↦ ∏ l, Real.exp (B_in i l * |w l|))
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (fun i ↦ discreteZetaIntegrable_exp_prod_1d m_in hm_in (B_in i))
  have hint_out_prod : DiscreteZetaIntegrable (fun _ : Fin r_out ↦ μm) m_out
      (fun v_out ↦ ∏ i : Fin m, ∏ l : Fin r_out, Real.exp ((r_in * B_out i l) * |v_out l i|)) :=
    discreteZetaIntegrable_pi_prod (fun _ ↦ gaussianReal 0 1) m_out
      (fun i w ↦ ∏ l, Real.exp ((r_in * B_out i l) * |w l|))
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (fun i ↦ discreteZetaIntegrable_exp_prod_1d m_out hm_out (fun l ↦ r_in * B_out i l))
  have hZ_pack (u_out : Fin m → ℝ) :
      Measurable (fun p : (Fin r_out → Fin m → ℝ) × (Fin k₁ → Fin m → ℝ) ↦
        discreteZSph y_set b (Fin.snoc (Fin.append p.2 p.1) u_out) β s) :=
    (Finset.measurable_sum Finset.univ fun i₂ _ ↦ Real.measurable_exp.comp
      ((measurable_discreteLin_pack u_out (y_set i₂) b).const_mul β)).pow_const s
  have hsub (u_out : Fin m → ℝ) (v_out : Fin r_out → Fin m → ℝ) :
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ μm) m_in (fun v_in ↦ discreteZSph y_set b
        (Fin.snoc (Fin.append v_in v_out) u_out) β s) ∧
      discreteZetaSeq (fun _ : Fin k₁ ↦ μm) m_in (fun v_in ↦ discreteZSph y_set b
        (Fin.snoc (Fin.append v_in v_out) u_out) β s) ≤
        ((C₀ * ∏ i : Fin m, Real.exp (B (Fin.last (k₁ + r_out)) i * |u_out i|)) ^ r_in *
          discreteZetaSeq (fun _ : Fin k₁ ↦ μm) m_in E_in) *
          ∏ i : Fin m, ∏ l : Fin r_out, Real.exp ((r_in * B_out i l) * |v_out l i|) := by
    let cu := C₀ * ∏ i : Fin m, Real.exp (B (Fin.last (k₁ + r_out)) i * |u_out i|)
    let cv := ∏ i : Fin m, ∏ l : Fin r_out, Real.exp (B_out i l * |v_out l i|)
    have hcu : 0 ≤ cu := mul_nonneg hC₀ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hcv : 0 ≤ cv :=
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hcm := discreteZetaIntegrable_const_mul (fun _ : Fin k₁ ↦ μm) m_in hm_in
      (mul_nonneg hcu hcv) hE_nn hint_in_prod (Z := E_in)
    have hle_pt (v_in : Fin k₁ → Fin m → ℝ) :
        discreteZSph y_set b (Fin.snoc (Fin.append v_in v_out) u_out) β s ≤
          (cu * cv) * E_in v_in := by
      refine (hbd (Fin.snoc (Fin.append v_in v_out) u_out)).trans (le_of_eq ?_)
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_add]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right,
        cu, cv, E_in, B_in, B_out]
      rw [Finset.prod_comm
          (f := fun l i ↦ Real.exp (B (Fin.castAdd r_out l).castSucc i * |v_in l i|)),
        Finset.prod_comm
          (f := fun l i ↦ Real.exp (B (Fin.natAdd k₁ l).castSucc i * |v_out l i|))]
      ring
    have hm_sub := discreteZetaIntegrable_mono (fun _ : Fin k₁ ↦ μm) m_in hm_in
      ((hZ_pack u_out).comp (measurable_const.prodMk measurable_id))
      (fun _ ↦ (discreteZSph_pos hl₂ _ _ _ _ _).le) hle_pt hcm.1
    refine ⟨hm_sub.1, hm_sub.2.trans (le_of_eq ?_)⟩
    rw [hcm.2, Real.mul_rpow hcu hcv]
    have hprod_eq : cv ^ r_in =
        ∏ i : Fin m, ∏ l : Fin r_out, Real.exp ((r_in * B_out i l) * |v_out l i|) := by
      dsimp only [cv]
      rw [finset_prod_rpow Finset.univ _ fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [finset_prod_rpow Finset.univ _ fun _ _ ↦ (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun l _ ↦ by rw [← Real.exp_mul]; congr 1; ring
    rw [hprod_eq]; ring
  refine ⟨fun u_out v_out ↦ (hsub u_out v_out).1, fun u_out ↦ ?_⟩
  let c₂ := (C₀ * ∏ i : Fin m, Real.exp (B (Fin.last (k₁ + r_out)) i * |u_out i|)) ^ r_in *
    discreteZetaSeq (fun _ : Fin k₁ ↦ μm) m_in E_in
  have hc₂ : 0 ≤ c₂ := mul_nonneg (Real.rpow_nonneg (mul_nonneg hC₀
    (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) _)
    (discreteZetaSeq_nonneg _ _ hE_nn)
  have hcm := discreteZetaIntegrable_const_mul (fun _ : Fin r_out ↦ μm) m_out hm_out hc₂
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    hint_out_prod
  exact (discreteZetaIntegrable_mono (fun _ : Fin r_out ↦ μm) m_out hm_out
    (measurable_discreteZetaSeq_param _ m_in (hZ_pack u_out))
    (fun _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ (discreteZSph_pos hl₂ _ _ _ _ _).le)
    (fun v_out ↦ (hsub u_out v_out).2) hcm.1).1


end Papers.arxiv_2312_00071
