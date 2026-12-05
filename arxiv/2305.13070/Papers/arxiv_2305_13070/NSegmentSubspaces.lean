module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13070.NSegments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subspace Characterization of Area Attainable Points in `ℝ^n` (`n ≥ 4`)

Formalization of Proposition 2 (`main.tex`, lines 331–411) of Oleg Mushkarov and Nikolai Nikolov,
*Areas associated to a quadrilateral* (`arXiv:2305.13070v1`):

* The defining linear functionals `hyperplane9FormFin`, `hyperplane5FormFin`, and
  `hyperplane6FormFin` on `EuclideanSpace ℝ (Fin n)`, the subspaces `subspace9Fin`,
  `subspace5Fin`, `subspace6Fin` cut out by `n - 3` or `n - 2` linearly independent hyperplanes,
  and their linear independence proofs (`linearIndependent_hyperplane9FormFin`,
  `linearIndependent_hyperplane5FormFin`, `linearIndependent_hyperplane6FormFin`).
* Discrete maximum principle `discrete_max_principle_vanish` and scalar discrete convexity helpers
  `scalar_convex5_of_strict_ratios` and `scalar_convex6_of_pos`.
* **Proposition 2(a) (`prop_two_a`)**, the universal refutation `prop_two_a_single_ray_ne` of its
  literal single-ray statement, and **Proposition 2(b) (`prop_two_b`)** for `n ≥ 4`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators

/-! ### Subspaces, linear independence, and Proposition 2 (`n ≥ 4`) -/

/-- Linear functional defining the `i`-th hyperplane `(9)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hyperplane9FormFin {n : ℕ} (p p' : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := extendFin x i + cramerCPrev (extendFin p) (extendFin p') k i * extendFin x (k - 1) +
    cramerCCurr (extendFin p) (extendFin p') k i * extendFin x k +
    cramerCNext (extendFin p) (extendFin p') k i * extendFin x (k + 1)
  map_add' x y := by simp only [extendFin_ofLp_add]; ring
  map_smul' c x := by simp only [extendFin_ofLp_smul, RingHom.id_apply]; ring

/-- Linear functional defining the `i`-th hyperplane `(5)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hyperplane5FormFin {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x :=
    (extendFin p i * extendFin p' (i + 1) - extendFin p (i + 1) * extendFin p' i) *
      extendFin x (i - 1) +
    (extendFin p (i + 1) * extendFin p' (i - 1) - extendFin p (i - 1) * extendFin p' (i + 1)) *
      extendFin x i +
    (extendFin p (i - 1) * extendFin p' i - extendFin p i * extendFin p' (i - 1)) *
      extendFin x (i + 1)
  map_add' x y := by simp only [extendFin_ofLp_add]; ring
  map_smul' c x := by simp only [extendFin_ofLp_smul, RingHom.id_apply]; ring

/-- Linear functional defining the `i`-th hyperplane `(6)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hyperplane6FormFin {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x :=
    ((extendFin p (i + 1) + extendFin p i) / extendFin p (i - 1)) * extendFin x (i - 1) -
    ((extendFin p (i - 1) + 2 * extendFin p i + extendFin p (i + 1)) / extendFin p i) *
      extendFin x i +
    ((extendFin p (i - 1) + extendFin p i) / extendFin p (i + 1)) * extendFin x (i + 1)
  map_add' x y := by simp only [extendFin_ofLp_add]; ring
  map_smul' c x := by simp only [extendFin_ofLp_smul, RingHom.id_apply]; ring

/-- The `3`-dimensional subspace cut out by the `n - 3` hyperplanes `(9)` for a fixed `k`. -/
noncomputable def subspace9Fin {n : ℕ} (p p' : Fin n → ℝ) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ i : {i : Fin n // (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1},
    LinearMap.ker (hyperplane9FormFin p p' k i.1)

@[simp]
theorem mem_subspace9Fin_iff {n : ℕ} (p p' : Fin n → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ subspace9Fin p p' k ↔
      ∀ i : Fin n, (i : ℕ) ≠ k - 1 → (i : ℕ) ≠ k → (i : ℕ) ≠ k + 1 →
        hyperplane9AtFin p p' x k i := by
  simp only [subspace9Fin, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane9FormFin,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane9AtFin_def, hyperplane9At_def, Subtype.forall,
    and_imp]

/-- The `2`-dimensional subspace cut out by the `n - 2` hyperplanes `(5)`. -/
noncomputable def subspace5Fin {n : ℕ} (p p' : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n},
    LinearMap.ker (hyperplane5FormFin p p' i.1)

@[simp]
theorem mem_subspace5Fin_iff {n : ℕ} (p p' : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ subspace5Fin p p' ↔
      ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) + 1 < n → hyperplane5AtFin p p' x i := by
  simp only [subspace5Fin, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane5FormFin,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane5AtFin_def, hyperplane5At_def, Subtype.forall,
    and_imp]

/-- The `2`-dimensional subspace cut out by the `n - 2` hyperplanes `(6)`. -/
noncomputable def subspace6Fin {n : ℕ} (p : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n},
    LinearMap.ker (hyperplane6FormFin p i.1)

@[simp]
theorem mem_subspace6Fin_iff {n : ℕ} (p : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ subspace6Fin p ↔
      ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) + 1 < n → hyperplane6AtFin p x i := by
  simp only [subspace6Fin, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane6FormFin,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane6AtFin_def, hyperplane6At_def, Subtype.forall,
    and_imp]

theorem card_offThreeIndices {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    Fintype.card {i : Fin n // (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1} = n - 3 := by
  let P : Fin n → Prop := fun i ↦ (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1
  have hcomp : (Finset.univ.filter (fun i : Fin n ↦ ¬P i)) =
      {⟨k - 1, by omega⟩, ⟨k, by omega⟩, ⟨k + 1, hk2⟩} := by
    ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have h12 : (⟨k - 1, by omega⟩ : Fin n) ∉
      ({⟨k, by omega⟩, ⟨k + 1, hk2⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h23 : (⟨k, by omega⟩ : Fin n) ∉ ({⟨k + 1, hk2⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  have hsum : (Finset.univ.filter P).card +
      (Finset.univ.filter (fun i : Fin n ↦ ¬P i)).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if P i then 1 else 0) + (if ¬P i then 1 else 0) = 1 := fun i _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]; simp
  rw [hcomp, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
    Finset.card_singleton] at hsum
  have hcongr : (Finset.univ.filter
      (fun i : Fin n ↦ (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1)).card =
      (Finset.univ.filter P).card := congrArg Finset.card (Finset.filter_congr (fun _ _ ↦ Iff.rfl))
  rw [Fintype.card_subtype, hcongr]; omega

theorem card_interiorIndices {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} = n - 2 := by
  let P : Fin n → Prop := fun i ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n
  have hcomp : (Finset.univ.filter (fun i : Fin n ↦ ¬P i)) =
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have h12 : (⟨0, by omega⟩ : Fin n) ∉ ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  have hsum : (Finset.univ.filter P).card +
      (Finset.univ.filter (fun i : Fin n ↦ ¬P i)).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if P i then 1 else 0) + (if ¬P i then 1 else 0) = 1 := fun i _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]; simp
  rw [hcomp, Finset.card_insert_of_notMem h12, Finset.card_singleton] at hsum
  dsimp [P] at hsum; rw [Fintype.card_subtype]; omega

theorem extendFin_single_of_ne {n : ℕ} (j : Fin n) (m : ℕ) (hm : m ≠ (j : ℕ)) :
    extendFin (EuclideanSpace.single j (1 : ℝ)) m = 0 := by
  by_cases hlt : m < n
  · rw [extendFin_lt _ hlt]
    have hne : (⟨m, hlt⟩ : Fin n) ≠ j := fun h ↦ hm (congrArg Fin.val h)
    simp [EuclideanSpace.single, hne]
  · exact extendFin_ge _ (Nat.not_lt.mp hlt)

theorem extendFin_single_self {n : ℕ} (j : Fin n) :
    extendFin (EuclideanSpace.single j (1 : ℝ)) j = 1 := by
  rw [extendFin_lt _ j.2]; simp [EuclideanSpace.single]

/-- The `n - 3` hyperplane functionals `(9)` are linearly independent. -/
theorem linearIndependent_hyperplane9FormFin {n : ℕ} (p p' : Fin n → ℝ) (k : ℕ) :
    LinearIndependent ℝ
      (fun i : {i : Fin n // (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1} ↦
        hyperplane9FormFin p p' k i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have heval := congrArg (fun f ↦ f (EuclideanSpace.single j.1 (1 : ℝ))) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
  have hterm : ∀ s : {i : Fin n // (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1},
      hyperplane9FormFin p p' k s.1 (EuclideanSpace.single j.1 (1 : ℝ)) =
        if s = j then 1 else 0 := by
    intro s
    simp only [hyperplane9FormFin, LinearMap.coe_mk, AddHom.coe_mk,
      extendFin_single_of_ne j.1 (k - 1) j.2.1.symm,
      extendFin_single_of_ne j.1 k j.2.2.1.symm,
      extendFin_single_of_ne j.1 (k + 1) j.2.2.2.symm]
    by_cases hsj : s = j
    · subst hsj; simp
    · have hne : (s.1 : ℕ) ≠ (j.1 : ℕ) := fun h ↦ hsj (Subtype.ext (Fin.ext h))
      rw [extendFin_single_of_ne j.1 s.1 hne]; simp [hsj]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at heval
  exact heval

/-- Linear independence of the `n - 2` tridiagonal hyperplane functionals when the upper-diagonal
coefficients are nonzero. -/
theorem linearIndependent_tridiagFormFin {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (A B C : ℕ → ℝ)
    (hF : ∀ (s : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      1 ≤ (s : ℕ) → (s : ℕ) + 1 < n →
      F s x = A s * extendFin x (s - 1) + B s * extendFin x s + C s * extendFin x (s + 1))
    (hC : ∀ m, 1 ≤ m → m + 1 < n → C m ≠ 0) :
    LinearIndependent ℝ
      (fun i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} ↦ F i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hdown : ∀ d (s : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n}),
      n - 2 - (s : ℕ) < d → c s = 0 from
    fun s ↦ hdown (n - 2 - (s : ℕ) + 1) s (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro s hs; omega
  | succ d ih =>
    intro s hs
    by_cases hlt : n - 2 - (s : ℕ) < d
    · exact ih s hlt
    · have hsm : n - 2 - (s : ℕ) = d := by omega
      let e := EuclideanSpace.single (⟨(s : ℕ) + 1, s.2.2⟩ : Fin n) (1 : ℝ)
      have heval := congrArg (fun f ↦ f e) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        at heval
      have hterm : ∀ t : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n},
          c t * F t.1 e = if t = s then c s * C s else 0 := by
        intro t
        by_cases hgt : (s : ℕ) < (t : ℕ)
        · have hne : t ≠ s := fun h ↦ by subst h; omega
          simp [ih t (by omega), hne]
        · rw [hF t.1 e t.2.1 t.2.2, extendFin_single_of_ne _ (t - 1) (by simp; omega),
            extendFin_single_of_ne _ t (by simp; omega)]
          by_cases hts : t = s
          · subst hts; rw [extendFin_single_self ⟨(t : ℕ) + 1, t.2.2⟩]; simp
          · have hne : (t : ℕ) + 1 ≠ (s : ℕ) + 1 :=
              fun h ↦ hts (Subtype.ext (Fin.ext (by omega)))
            rw [extendFin_single_of_ne _ (t + 1) (by simpa using hne)]; simp [hts]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
      exact (mul_eq_zero.mp heval).resolve_right (hC s s.2.1 s.2.2)

theorem linearIndependent_hyperplane5FormFin {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0)
    (hnprop : ¬ IsProportionalFin p p') :
    LinearIndependent ℝ
      (fun i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} ↦ hyperplane5FormFin p p' i.1) := by
  have hdich := deltaAtFin_eq_zero_dichotomy (by omega) hp hp' hdelta
  have hmono : ∀ i j : Fin n, i ≠ j → p i * p' j ≠ p j * p' i := by
    rcases hdich with hprop | hsm | hsa
    · exact absurd hprop hnprop
    · intro i j hij hcross
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hlt' := hsm hlt; rw [div_lt_div_iff₀ (hp' i) (hp' j)] at hlt'; linarith
      · exact hij rfl
      · have hlt' := hsm hgt; rw [div_lt_div_iff₀ (hp' j) (hp' i)] at hlt'; linarith
    · intro i j hij hcross
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hlt' := hsa hlt; rw [div_lt_div_iff₀ (hp' j) (hp' i)] at hlt'; linarith
      · exact hij rfl
      · have hlt' := hsa hgt; rw [div_lt_div_iff₀ (hp' i) (hp' j)] at hlt'; linarith
  refine linearIndependent_tridiagFormFin (hyperplane5FormFin p p')
    (fun m ↦ extendFin p m * extendFin p' (m + 1) - extendFin p (m + 1) * extendFin p' m)
    (fun m ↦ extendFin p (m + 1) * extendFin p' (m - 1) -
      extendFin p (m - 1) * extendFin p' (m + 1))
    (fun m ↦ extendFin p (m - 1) * extendFin p' m - extendFin p m * extendFin p' (m - 1))
    (fun s x _ _ ↦ rfl) ?_
  intro m hm1 hm2
  rw [extendFin_lt p (by omega : m - 1 < n), extendFin_lt p' (by omega : m < n),
    extendFin_lt p (by omega : m < n), extendFin_lt p' (by omega : m - 1 < n)]
  exact sub_ne_zero.mpr (hmono ⟨m - 1, by omega⟩ ⟨m, by omega⟩
    (fun h ↦ by simp [Fin.ext_iff] at h; omega))

theorem linearIndependent_hyperplane6FormFin {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    LinearIndependent ℝ
      (fun i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} ↦ hyperplane6FormFin p i.1) := by
  refine linearIndependent_tridiagFormFin (hyperplane6FormFin p)
    (fun m ↦ (extendFin p (m + 1) + extendFin p m) / extendFin p (m - 1))
    (fun m ↦ -((extendFin p (m - 1) + 2 * extendFin p m + extendFin p (m + 1)) / extendFin p m))
    (fun m ↦ (extendFin p (m - 1) + extendFin p m) / extendFin p (m + 1))
    (fun s x _ _ ↦ by dsimp [hyperplane6FormFin]; ring) ?_
  intro m hm1 hm2
  rw [extendFin_lt p (by omega : m - 1 < n), extendFin_lt p (by omega : m < n),
    extendFin_lt p (by omega : m + 1 < n)]
  exact ne_of_gt (div_pos (add_pos (hp _) (hp _)) (hp _))

/-- Discrete maximum principle: any sequence `u : ℕ → ℝ` vanishing at `0` and `n - 1` (`n ≥ 2`)
that satisfies a strict convex combination relation at every interior index `1 ≤ i ≤ n - 2`
vanishes identically on `{0, ..., n - 1}`. -/
theorem discrete_max_principle_vanish {n : ℕ} (hn : 2 ≤ n) (u w₁ w₂ : ℕ → ℝ)
    (hu0 : u 0 = 0) (hun : u (n - 1) = 0)
    (hw1 : ∀ i, 1 ≤ i → i + 1 < n → 0 < w₁ i)
    (hw2 : ∀ i, 1 ≤ i → i + 1 < n → 0 < w₂ i)
    (hwsum : ∀ i, 1 ≤ i → i + 1 < n → w₁ i + w₂ i = 1)
    (hrec : ∀ i, 1 ≤ i → i + 1 < n → u i = w₁ i * u (i - 1) + w₂ i * u (i + 1)) :
    ∀ j, j < n → u j = 0 := by
  have hnonpos : ∀ (v : ℕ → ℝ), v 0 = 0 → v (n - 1) = 0 →
      (∀ i, 1 ≤ i → i + 1 < n → v i = w₁ i * v (i - 1) + w₂ i * v (i + 1)) →
      ∀ j, j < n → v j ≤ 0 := by
    intro v hv0 hvn hvrec
    by_contra hex; push Not at hex
    rcases hex with ⟨j₀, hj₀n, hj₀pos⟩
    have hne : (Finset.range n).Nonempty := ⟨j₀, Finset.mem_range.mpr hj₀n⟩
    set M := (Finset.range n).sup' hne v
    have hM_pos : 0 < M := lt_of_lt_of_le hj₀pos (Finset.le_sup' v (Finset.mem_range.mpr hj₀n))
    let P : ℕ → Prop := fun i ↦ i < n ∧ v i = M
    have hexP : ∃ i, P i := by
      rcases Finset.exists_mem_eq_sup' hne v with ⟨i, hi, hvi⟩
      exact ⟨i, Finset.mem_range.mp hi, hvi.symm⟩
    classical
    let i := Nat.find hexP
    have hiP : P i := Nat.find_spec hexP
    have himin : ∀ m < i, ¬P m := fun m hm ↦ Nat.find_min hexP hm
    have hi0 : i ≠ 0 := fun h ↦ by have : v 0 = M := h ▸ hiP.2; linarith
    have hin : i ≠ n - 1 := fun h ↦ by have : v (n - 1) = M := h ▸ hiP.2; linarith
    have hi1 : 1 ≤ i := by omega
    have hi2 : i + 1 < n := by omega
    have hprev : v (i - 1) < M := lt_of_le_of_ne
      (Finset.le_sup' v (Finset.mem_range.mpr (by omega)))
      (fun h ↦ himin (i - 1) (by omega) ⟨by omega, h⟩)
    have hnext : v (i + 1) ≤ M := Finset.le_sup' v (Finset.mem_range.mpr hi2)
    have hr := hvrec i hi1 hi2
    rw [hiP.2] at hr
    have h1 := mul_pos (hw1 i hi1 hi2) (sub_pos.mpr hprev)
    have h2 := mul_nonneg (le_of_lt (hw2 i hi1 hi2)) (sub_nonneg.mpr hnext)
    have h3 : w₁ i * (M - v (i - 1)) + w₂ i * (M - v (i + 1)) = 0 := by
      calc w₁ i * (M - v (i - 1)) + w₂ i * (M - v (i + 1))
          = (w₁ i + w₂ i) * M - (w₁ i * v (i - 1) + w₂ i * v (i + 1)) := by ring
        _ = 1 * M - M := by rw [hwsum i hi1 hi2, ← hr]
        _ = 0 := by ring
    linarith
  have hle0 := hnonpos u hu0 hun hrec
  have hge0 := hnonpos (fun j ↦ -u j) (by simp [hu0]) (by simp [hun])
    (fun i hi1 hi2 ↦ by rw [hrec i hi1 hi2]; ring)
  intro j hj; linarith [hle0 j hj, hge0 j hj]

/-- Pure scalar discrete-convexity helper for equation `(5)` when `p / p'` is strictly monotone. -/
theorem scalar_convex5_of_strict_ratios (am ai ap bm bi bp xm xi xp : ℝ)
    (hbm : 0 < bm) (hbi : 0 < bi) (hbp : 0 < bp)
    (hsame : 0 < (ai * bp - ap * bi) * (am * bi - ai * bm))
    (heq : (ai * bp - ap * bi) * xm + (ap * bm - am * bp) * xi + (am * bi - ai * bm) * xp = 0) :
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧ xi / bi = w₁ * (xm / bm) + w₂ * (xp / bp) := by
  set A := ai * bp - ap * bi
  set C := am * bi - ai * bm
  set B := am * bp - ap * bm
  have hrel : B * bi = A * bm + C * bp := by dsimp [A, B, C]; ring
  have hB_sign : (A < 0 ∧ C < 0 ∧ B < 0) ∨ (0 < A ∧ 0 < C ∧ 0 < B) := by
    rcases lt_trichotomy A 0 with hA | hA | hA
    · have hC : C < 0 := by nlinarith
      exact Or.inl ⟨hA, hC, by nlinarith⟩
    · rw [hA, zero_mul] at hsame; linarith
    · have hC : 0 < C := by nlinarith
      exact Or.inr ⟨hA, hC, by nlinarith⟩
  have hB0 : B ≠ 0 := by
    rcases hB_sign with ⟨_, _, hB⟩ | ⟨_, _, hB⟩
    · exact ne_of_lt hB
    · exact ne_of_gt hB
  have hB_ne : B * bi ≠ 0 := mul_ne_zero hB0 (ne_of_gt hbi)
  refine ⟨(A * bm) / (B * bi), (C * bp) / (B * bi), ?_, ?_, ?_, ?_⟩
  · rcases hB_sign with ⟨hA, _, hB⟩ | ⟨hA, _, hB⟩
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hA hbm) (mul_neg_of_neg_of_pos hB hbi)
    · exact div_pos (mul_pos hA hbm) (mul_pos hB hbi)
  · rcases hB_sign with ⟨_, hC, hB⟩ | ⟨_, hC, hB⟩
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hC hbp) (mul_neg_of_neg_of_pos hB hbi)
    · exact div_pos (mul_pos hC hbp) (mul_pos hB hbi)
  · rw [← add_div, (div_eq_one_iff_eq hB_ne).mpr hrel.symm]
  · have hxi' : B * xi = A * xm + C * xp := by
      dsimp [A, B, C] at heq ⊢; linear_combination -heq
    have h1 : (A * bm) / (B * bi) * (xm / bm) = (A * xm) / (B * bi) := by
      field_simp [ne_of_gt hbm, hB_ne]
    have h2 : (C * bp) / (B * bi) * (xp / bp) = (C * xp) / (B * bi) := by
      field_simp [ne_of_gt hbp, hB_ne]
    calc xi / bi = (B * xi) / (B * bi) := (mul_div_mul_left xi bi hB0).symm
      _ = (A * xm + C * xp) / (B * bi) := by rw [hxi']
      _ = (A * xm) / (B * bi) + (C * xp) / (B * bi) := add_div _ _ _
      _ = (A * bm) / (B * bi) * (xm / bm) + (C * bp) / (B * bi) * (xp / bp) := by rw [h1, h2]

/-- Pure scalar discrete-convexity helper for equation `(6)` when `p > 0`. -/
theorem scalar_convex6_of_pos (am ai ap xm xi xp : ℝ)
    (ham : 0 < am) (hai : 0 < ai) (hap : 0 < ap)
    (heq : ((ap + ai) / am) * xm - ((am + 2 * ai + ap) / ai) * xi + ((am + ai) / ap) * xp = 0) :
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧ xi / ai = w₁ * (xm / am) + w₂ * (xp / ap) := by
  set D := (am + 2 * ai + ap) * ai
  have hD : 0 < D := by positivity
  refine ⟨((ap + ai) * ai) / D, ((am + ai) * ai) / D,
    div_pos (by positivity) hD, div_pos (by positivity) hD, ?_, ?_⟩
  · field_simp [ne_of_gt hD]; dsimp [D]; ring
  · field_simp [ne_of_gt ham, ne_of_gt hai, ne_of_gt hap, ne_of_gt hD] at heq ⊢
    dsimp [D]; linear_combination -ai * heq

/-- Linear independence of `vecV1Fin p`, `vecV2Fin p'`, `vecV3Fin p p'` when `Δ_k ≠ 0`. -/
theorem linearIndependent_vecV123 {n : ℕ} {p p' : Fin n → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (hdelta : deltaAtFin p p' k ≠ 0) :
    LinearIndependent ℝ ![vecV1Fin p, vecV2Fin p', vecV3Fin p p'] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hv0 : (![vecV1Fin p, vecV2Fin p', vecV3Fin p p'] : Fin 3 → EuclideanSpace ℝ (Fin n)) 0 =
      vecV1Fin p := rfl
  have hv1 : (![vecV1Fin p, vecV2Fin p', vecV3Fin p p'] : Fin 3 → EuclideanSpace ℝ (Fin n)) 1 =
      vecV2Fin p' := rfl
  have hv2 : (![vecV1Fin p, vecV2Fin p', vecV3Fin p p'] : Fin 3 → EuclideanSpace ℝ (Fin n)) 2 =
      vecV3Fin p p' := rfl
  rw [hv0, hv1, hv2] at hg
  have he (j : ℕ) (hj : j < n) :
      g 0 * extendFin p j + g 1 * extendFin p' j +
        g 2 * seqPrefixWeight (extendFin p) (extendFin p') j = 0 := by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨j, hj⟩) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply] at h
    rw [← extendFin_lt p hj, ← extendFin_lt p' hj, ← seqPrefixWeight_extendFin] at h
    exact h
  have e0 := he (k - 1) (by omega); have e1 := he k (by omega); have e2 := he (k + 1) hk2
  set a₁ := extendFin p (k - 1); set a₂ := extendFin p k; set a₃ := extendFin p (k + 1)
  set b₁ := extendFin p' (k - 1); set b₂ := extendFin p' k; set b₃ := extendFin p' (k + 1)
  set c₁ := seqPrefixWeight (extendFin p) (extendFin p') (k - 1)
  set c₂ := seqPrefixWeight (extendFin p) (extendFin p') k
  set c₃ := seqPrefixWeight (extendFin p) (extendFin p') (k + 1)
  have hD : det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ ≠ 0 := by
    dsimp [a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
    rw [det3_seqPrefixWeight_eq_neg_deltaAt _ _ hk1, ← deltaAtFin_eq_deltaAt_extendFin p p' hk1 hk2]
    exact neg_ne_zero.mpr hdelta
  have hg0 : g 0 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination (b₂ * c₃ - b₃ * c₂) * e0 -
      (b₁ * c₃ - b₃ * c₁) * e1 + (b₁ * c₂ - b₂ * c₁) * e2
  have hg1 : g 1 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination -(a₂ * c₃ - a₃ * c₂) * e0 +
      (a₁ * c₃ - a₃ * c₁) * e1 - (a₁ * c₂ - a₂ * c₁) * e2
  have hg2 : g 2 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination (a₂ * b₃ - a₃ * b₂) * e0 -
      (a₁ * b₃ - a₃ * b₁) * e1 + (a₁ * b₂ - a₂ * b₁) * e2
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hD
  · exact (mul_eq_zero.mp hg1).resolve_right hD
  · exact (mul_eq_zero.mp hg2).resolve_right hD

/-- When `Δ_k ≠ 0`, the subspace cut out by the `n - 3` hyperplanes `(9)` equals
`Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'}` and has dimension `3`. -/
theorem subspace9Fin_eq_span {n : ℕ} {p p' : Fin n → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (hdelta : deltaAtFin p p' k ≠ 0) :
    subspace9Fin p p' k = Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} := by
  have hdelta_seq : deltaAt (extendFin p) (extendFin p') k ≠ 0 := by
    rw [← deltaAtFin_eq_deltaAt_extendFin p p' hk1 hk2]; exact hdelta
  apply le_antisymm
  · intro x hx
    rw [mem_subspace9Fin_iff] at hx
    set a₁ := extendFin p (k - 1); set a₂ := extendFin p k; set a₃ := extendFin p (k + 1)
    set b₁ := extendFin p' (k - 1); set b₂ := extendFin p' k; set b₃ := extendFin p' (k + 1)
    set c₁ := seqPrefixWeight (extendFin p) (extendFin p') (k - 1)
    set c₂ := seqPrefixWeight (extendFin p) (extendFin p') k
    set c₃ := seqPrefixWeight (extendFin p) (extendFin p') (k + 1)
    set D := det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    have hD : D ≠ 0 := by
      dsimp [D, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
      rw [det3_seqPrefixWeight_eq_neg_deltaAt _ _ hk1]; exact neg_ne_zero.mpr hdelta_seq
    set u₁ := extendFin x (k - 1); set u₂ := extendFin x k; set u₃ := extendFin x (k + 1)
    set α := det3 u₁ u₂ u₃ b₁ b₂ b₃ c₁ c₂ c₃ / D
    set β := det3 a₁ a₂ a₃ u₁ u₂ u₃ c₁ c₂ c₃ / D
    set γ := det3 a₁ a₂ a₃ b₁ b₂ b₃ u₁ u₂ u₃ / D
    set y : EuclideanSpace ℝ (Fin n) := α • vecV1Fin p + β • vecV2Fin p' + γ • vecV3Fin p p'
    have hy_mem : y ∈ Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} :=
      add_mem (add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ γ (Submodule.subset_span (by simp)))
    have hy_eq : extendFin y = fun j ↦
        1 * (α * extendFin p j + β * extendFin p' j) +
          γ * seqPrefixWeight (extendFin p) (extendFin p') j := by
      ext j
      by_cases hj : j < n
      · rw [extendFin_lt y hj, extendFin_lt p hj, extendFin_lt p' hj]
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply, ← seqPrefixWeight_extendFin]; ring
      · rw [extendFin_ge y (Nat.not_lt.mp hj), extendFin_ge p (Nat.not_lt.mp hj),
          extendFin_ge p' (Nat.not_lt.mp hj)]
        simp [seqPrefixWeight_def, extendFin_ge p (Nat.not_lt.mp hj),
          extendFin_ge p' (Nat.not_lt.mp hj)]
    have hk_eq : extendFin y (k - 1) = u₁ ∧ extendFin y k = u₂ ∧ extendFin y (k + 1) = u₃ := by
      rw [hy_eq]; refine ⟨?_, ?_, ?_⟩
      · dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]; field_simp [hD]
        dsimp [D]; simp only [det3_def]; ring
      · dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]; field_simp [hD]
        dsimp [D]; simp only [det3_def]; ring
      · dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]; field_simp [hD]
        dsimp [D]; simp only [det3_def]; ring
    have hy_sub : ∀ i : Fin n, (i : ℕ) ≠ k - 1 → (i : ℕ) ≠ k → (i : ℕ) ≠ k + 1 →
        hyperplane9AtFin p p' y k i := by
      intro i _ _ _; simp only [hyperplane9AtFin_def, hy_eq]
      exact hyperplane9At_linear _ _ _ _ k i 1 γ
        (hyperplane9At_linear _ _ _ _ k i α β
          (hyperplane9At_left _ _ hk1 hdelta_seq i) (hyperplane9At_right _ _ hk1 hdelta_seq i))
        (hyperplane9At_seqPrefixWeight _ _ hk1 hdelta_seq i)
    have hxy : x = y := by
      ext i
      by_cases h1 : (i : ℕ) = k - 1
      · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext h1
        rw [hi]; simpa [u₁, extendFin_lt _ (by omega : k - 1 < n)] using hk_eq.1.symm
      · by_cases h2 : (i : ℕ) = k
        · have hi : i = ⟨k, by omega⟩ := Fin.ext h2
          rw [hi]; simpa [u₂, extendFin_lt _ (by omega : k < n)] using hk_eq.2.1.symm
        · by_cases h3 : (i : ℕ) = k + 1
          · have hi : i = ⟨k + 1, hk2⟩ := Fin.ext h3
            rw [hi]; simpa [u₃, extendFin_lt _ hk2] using hk_eq.2.2.symm
          · have hxi := hx i h1 h2 h3; have hyi := hy_sub i h1 h2 h3
            simp only [hyperplane9AtFin_def, hyperplane9At_def, extendFin_lt x i.2,
              extendFin_lt y i.2, hk_eq.1, hk_eq.2.1, hk_eq.2.2] at hxi hyi; linarith
    rwa [hxy]
  · refine Submodule.span_le.mpr ?_
    rintro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [SetLike.mem_coe, mem_subspace9Fin_iff]; intro i _ _ _
      exact hyperplane9At_left _ _ hk1 hdelta_seq i
    · rw [SetLike.mem_coe, mem_subspace9Fin_iff]; intro i _ _ _
      exact hyperplane9At_right _ _ hk1 hdelta_seq i
    · rw [SetLike.mem_coe, mem_subspace9Fin_iff]; intro i _ _ _
      simp only [hyperplane9AtFin_def, extendFin_vecV3Fin]
      exact hyperplane9At_seqPrefixWeight _ _ hk1 hdelta_seq i

theorem finrank_subspace9Fin {n : ℕ} {p p' : Fin n → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (hdelta : deltaAtFin p p' k ≠ 0) :
    Module.finrank ℝ (subspace9Fin p p' k) = 3 := by
  rw [subspace9Fin_eq_span hk1 hk2 hdelta]
  have hrange : ({vecV1Fin p, vecV2Fin p', vecV3Fin p p'} : Set (EuclideanSpace ℝ (Fin n))) =
      Set.range ![vecV1Fin p, vecV2Fin p', vecV3Fin p p'] := by ext x; simp [or_comm, or_left_comm]
  rw [hrange, finrank_span_eq_card (linearIndependent_vecV123 hk1 hk2 hdelta), Fintype.card_fin]

/-- **Proposition 2(a)** (`main.tex`, lines 333–338, 390–410): when `n ≥ 4` and at least one
`Δ_i ≠ 0`, `AreaAttainableFin n p p'` is the union of two disjoint open trihedral angles
`OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄` contained in the `3`-dimensional
subspace cut out by `n - 3` linearly independent hyperplanes `(9)`, sharing the open face
`OpenAngle v₁ v₂` which contains the central ray `OpenRay (v₁ + v₂)` disjoint from its edges. -/
theorem prop_two_a {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hex : ∃ i, 1 ≤ i ∧ i + 1 < n ∧ deltaAtFin p p' i ≠ 0) :
    AreaAttainableFin n p p' =
      OpenAngle (vecV1Fin p) (vecV2Fin p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') ∧
    Disjoint (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p'))
      (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p')) ∧
    OpenRay (vecV1Fin p + vecV2Fin p') ⊆ OpenAngle (vecV1Fin p) (vecV2Fin p') ∧
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV1Fin p)) ∧
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV2Fin p')) ∧
    ∃ k, 1 ≤ k ∧ k + 1 < n ∧ deltaAtFin p p' k ≠ 0 ∧
      LinearIndependent ℝ
        (fun i : {i : Fin n // (i : ℕ) ≠ k - 1 ∧ (i : ℕ) ≠ k ∧ (i : ℕ) ≠ k + 1} ↦
          hyperplane9FormFin p p' k i.1) ∧
      AreaAttainableFin n p p' ⊆ (subspace9Fin p p' k : Set (EuclideanSpace ℝ (Fin n))) ∧
      subspace9Fin p p' k = Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} ∧
      Module.finrank ℝ (subspace9Fin p p' k) = 3 := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨k, hk1, hk2, hdelta⟩
  have hli_fun := Fintype.linearIndependent_iff.mp (linearIndependent_vecV123 hk1 hk2 hdelta)
  have hunion := areaAttainableFin_eq_union hp hp'
  have hv4 : vecV4Fin p p' =
      (∑ j : Fin n, p' j) • vecV1Fin p + (∑ j : Fin n, p j) • vecV2Fin p' - vecV3Fin p p' :=
    eq_sub_of_add_eq' (vecV3Fin_add_vecV4Fin p p')
  have hdisj : Disjoint (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p'))
      (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p')) := by
    rw [Set.disjoint_left]
    rintro x ⟨a₁, b₁, c₁, _, _, hc₁, rfl⟩ ⟨a₂, b₂, c₂, _, _, hc₂, hx2⟩
    rw [hv4] at hx2
    have hcomb : (a₁ - a₂ - c₂ * ∑ j : Fin n, p' j) • vecV1Fin p +
        (b₁ - b₂ - c₂ * ∑ j : Fin n, p j) • vecV2Fin p' +
        (c₁ + c₂) • vecV3Fin p p' = 0 := by
      calc _ = (a₁ • vecV1Fin p + b₁ • vecV2Fin p' + c₁ • vecV3Fin p p') -
            (a₂ • vecV1Fin p + b₂ • vecV2Fin p' +
              c₂ • ((∑ j : Fin n, p' j) • vecV1Fin p +
                (∑ j : Fin n, p j) • vecV2Fin p' - vecV3Fin p p')) := by module
        _ = 0 := sub_eq_zero.mpr hx2
    have hc_sum : c₁ + c₂ = 0 :=
      hli_fun ![a₁ - a₂ - c₂ * ∑ j : Fin n, p' j, b₁ - b₂ - c₂ * ∑ j : Fin n, p j, c₁ + c₂]
        (by rw [Fin.sum_univ_three]; exact hcomb) 2
    linarith
  have hray1 : Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV1Fin p)) := by
    rw [Set.disjoint_left]; rintro x ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
    have hcomb : (t - s) • vecV1Fin p + t • vecV2Fin p' + (0 : ℝ) • vecV3Fin p p' = 0 := by
      calc _ = t • (vecV1Fin p + vecV2Fin p') - s • vecV1Fin p := by module
        _ = 0 := sub_eq_zero.mpr hs
    have ht0 : t = 0 := hli_fun ![t - s, t, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 1
    linarith
  have hray2 : Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV2Fin p')) := by
    rw [Set.disjoint_left]; rintro x ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
    have hcomb : t • vecV1Fin p + (t - s) • vecV2Fin p' + (0 : ℝ) • vecV3Fin p p' = 0 := by
      calc _ = t • (vecV1Fin p + vecV2Fin p') - s • vecV2Fin p' := by module
        _ = 0 := sub_eq_zero.mpr hs
    have ht0 : t = 0 := hli_fun ![t, t - s, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 0
    linarith
  have hsub9 : AreaAttainableFin n p p' ⊆
      (subspace9Fin p p' k : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hunion, subspace9Fin_eq_span hk1 hk2 hdelta]
    have hv1 : vecV1Fin p ∈ Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} :=
      Submodule.subset_span (by simp)
    have hv2 : vecV2Fin p' ∈ Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} :=
      Submodule.subset_span (by simp)
    have hv3 : vecV3Fin p p' ∈ Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} :=
      Submodule.subset_span (by simp)
    have hv4_mem : vecV4Fin p p' ∈ Submodule.span ℝ {vecV1Fin p, vecV2Fin p', vecV3Fin p p'} := by
      rw [hv4]
      exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hv3
    rintro x ((⟨a, b, _, _, rfl⟩ | ⟨a, b, c, _, _, _, rfl⟩) | ⟨a, b, c, _, _, _, rfl⟩)
    · exact add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2)
    · exact add_mem (add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2))
        (Submodule.smul_mem _ c hv3)
    · exact add_mem (add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2))
        (Submodule.smul_mem _ c hv4_mem)
  exact ⟨hunion, hdisj, openRay_add_subset_openAngle _ _, hray1, hray2,
    ⟨k, hk1, hk2, hdelta, linearIndependent_hyperplane9FormFin p p' k,
      hsub9, subspace9Fin_eq_span hk1 hk2 hdelta,
      finrank_subspace9Fin hk1 hk2 hdelta⟩⟩

/-- Universal refutation of the literal single-ray description in Proposition 2(a) (`PON2`,
`main.tex`, lines 333–338, 390): whenever `n ≥ 4` and at least one `Δ_i ≠ 0`,
`AreaAttainableFin n p p'` is never equal to the union of any single open ray `OpenRay w` with
the two open trihedral angles `OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄`,
because trapezoids with `AB ∥ CD` realize the entire open face `OpenAngle v₁ v₂`. -/
theorem prop_two_a_single_ray_ne {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hex : ∃ i, 1 ≤ i ∧ i + 1 < n ∧ deltaAtFin p p' i ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    AreaAttainableFin n p p' ≠
      OpenRay w ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨k, hk1, hk2, hdelta⟩
  have hli_fun := Fintype.linearIndependent_iff.mp (linearIndependent_vecV123 hk1 hk2 hdelta)
  have hv4 : vecV4Fin p p' =
      (∑ j : Fin n, p' j) • vecV1Fin p + (∑ j : Fin n, p j) • vecV2Fin p' - vecV3Fin p p' :=
    eq_sub_of_add_eq' (vecV3Fin_add_vecV4Fin p p')
  have hnot_tri : ∀ a b : ℝ,
      a • vecV1Fin p + b • vecV2Fin p' ∉
        OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∧
      a • vecV1Fin p + b • vecV2Fin p' ∉
        OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
    intro a b
    constructor
    · rintro ⟨a', b', c', _, _, hc', hx⟩
      have hcomb : (a' - a) • vecV1Fin p + (b' - b) • vecV2Fin p' + c' • vecV3Fin p p' = 0 := by
        calc _ = (a' • vecV1Fin p + b' • vecV2Fin p' + c' • vecV3Fin p p') -
              (a • vecV1Fin p + b • vecV2Fin p') := by module
          _ = 0 := sub_eq_zero.mpr hx.symm
      have hc0 : c' = 0 :=
        hli_fun ![a' - a, b' - b, c'] (by rw [Fin.sum_univ_three]; exact hcomb) 2
      linarith
    · rintro ⟨a', b', c', _, _, hc', hx⟩
      rw [hv4] at hx
      have hcomb : (a' + c' * ∑ j : Fin n, p' j - a) • vecV1Fin p +
          (b' + c' * ∑ j : Fin n, p j - b) • vecV2Fin p' + (-c') • vecV3Fin p p' = 0 := by
        calc _ = (a' • vecV1Fin p + b' • vecV2Fin p' +
              c' • ((∑ j : Fin n, p' j) • vecV1Fin p +
                (∑ j : Fin n, p j) • vecV2Fin p' - vecV3Fin p p')) -
              (a • vecV1Fin p + b • vecV2Fin p') := by module
          _ = 0 := sub_eq_zero.mpr hx.symm
      have hc0 : -c' = 0 :=
        hli_fun ![a' + c' * ∑ j : Fin n, p' j - a, b' + c' * ∑ j : Fin n, p j - b, -c']
          (by rw [Fin.sum_univ_three]; exact hcomb) 2
      linarith
  intro heq
  have hmem_ray : ∀ a b : ℝ, 0 < a → 0 < b → a • vecV1Fin p + b • vecV2Fin p' ∈ OpenRay w := by
    intro a b ha hb
    have hmem : a • vecV1Fin p + b • vecV2Fin p' ∈ AreaAttainableFin n p p' := by
      rw [areaAttainableFin_eq_union hp hp']
      exact Or.inl (Or.inl ⟨a, b, ha, hb, rfl⟩)
    rw [heq] at hmem
    rcases hmem with (hr | h3) | h4
    · exact hr
    · exact ((hnot_tri a b).1 h3).elim
    · exact ((hnot_tri a b).2 h4).elim
  rcases hmem_ray 1 1 zero_lt_one zero_lt_one with ⟨t₁, ht₁, hx₁⟩
  rcases hmem_ray 1 2 zero_lt_one two_pos with ⟨t₂, _, hx₂⟩
  have hcomb : (t₂ - t₁) • vecV1Fin p + (t₂ - 2 * t₁) • vecV2Fin p' +
      (0 : ℝ) • vecV3Fin p p' = 0 := by
    calc _ = t₂ • ((1 : ℝ) • vecV1Fin p + (1 : ℝ) • vecV2Fin p') -
          t₁ • ((1 : ℝ) • vecV1Fin p + (2 : ℝ) • vecV2Fin p') := by module
      _ = t₂ • (t₁ • w) - t₁ • (t₂ • w) := by rw [← hx₁, ← hx₂]
      _ = 0 := by module
  have h1 : t₂ - t₁ = 0 :=
    hli_fun ![t₂ - t₁, t₂ - 2 * t₁, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 0
  have h2 : t₂ - 2 * t₁ = 0 :=
    hli_fun ![t₂ - t₁, t₂ - 2 * t₁, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 1
  linarith

/-- Boundary weight inequalities and `s_{n-1} t_0 - s_0 t_{n-1} > 0` for `n ≥ 2`. -/
theorem boundary_weights_bounds {n : ℕ} (hn : 2 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    prefixWeight p p' ⟨0, by omega⟩ = p ⟨0, by omega⟩ * p' ⟨0, by omega⟩ ∧
    suffixWeight p p' ⟨n - 1, by omega⟩ = p ⟨n - 1, by omega⟩ * p' ⟨n - 1, by omega⟩ ∧
    p ⟨0, by omega⟩ * p' ⟨n - 1, by omega⟩ + p' ⟨0, by omega⟩ * p ⟨n - 1, by omega⟩ +
      p' ⟨0, by omega⟩ * p ⟨0, by omega⟩ ≤ suffixWeight p p' ⟨0, by omega⟩ ∧
    p ⟨n - 1, by omega⟩ * p' ⟨0, by omega⟩ + p' ⟨n - 1, by omega⟩ * p ⟨0, by omega⟩ +
      p' ⟨n - 1, by omega⟩ * p ⟨n - 1, by omega⟩ ≤ prefixWeight p p' ⟨n - 1, by omega⟩ ∧
    0 < suffixWeight p p' ⟨0, by omega⟩ * prefixWeight p p' ⟨n - 1, by omega⟩ -
      prefixWeight p p' ⟨0, by omega⟩ * suffixWeight p p' ⟨n - 1, by omega⟩ := by
  set i0 : Fin n := ⟨0, by omega⟩; set in1 : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ in1 := fun h ↦ by simp [i0, in1, Fin.ext_iff] at h; omega
  have hpair : ∀ f : Fin n → ℝ, (∀ j, 0 < f j) → f i0 + f in1 ≤ ∑ j : Fin n, f j := by
    intro f hf
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i0, in1} : Finset (Fin n))) (fun j _ _ ↦ le_of_lt (hf j))
    rwa [Finset.sum_pair hne] at hsum
  have hs0 : prefixWeight p p' i0 = p i0 * p' i0 := by
    have hle : Finset.univ.filter (fun j : Fin n ↦ j ≤ i0) = {i0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff, i0]; omega
    simp only [prefixWeight_def, hle, Finset.sum_singleton]; ring
  have htn : suffixWeight p p' in1 = p in1 * p' in1 := by
    have hge : Finset.univ.filter (fun j : Fin n ↦ in1 ≤ j) = {in1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff, in1]; omega
    simp only [suffixWeight_def, hge, Finset.sum_singleton]; ring
  have ht0_ge : p i0 * p' in1 + p' i0 * p in1 + p' i0 * p i0 ≤ suffixWeight p p' i0 := by
    have hge : Finset.univ.filter (fun j : Fin n ↦ i0 ≤ j) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
        i0, iff_true]; exact Nat.zero_le _
    simp only [suffixWeight_def, hge]; nlinarith [hp i0, hp' i0, hpair p hp, hpair p' hp']
  have hsn_ge : p in1 * p' i0 + p' in1 * p i0 + p' in1 * p in1 ≤ prefixWeight p p' in1 := by
    have hle : Finset.univ.filter (fun j : Fin n ↦ j ≤ in1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
        in1, iff_true]; exact Nat.le_sub_one_of_lt j.2
    simp only [prefixWeight_def, hle]; nlinarith [hp in1, hp' in1, hpair p hp, hpair p' hp']
  refine ⟨hs0, htn, ht0_ge, hsn_ge, ?_⟩
  rw [hs0, htn]
  have hp0 := hp i0; have hp'0 := hp' i0; have hpn := hp in1; have hp'n := hp' in1
  have hprod : (p i0 * p' in1 + p' i0 * p in1) * (p in1 * p' i0 + p' in1 * p i0) ≤
      suffixWeight p p' i0 * prefixWeight p p' in1 :=
    mul_le_mul (by linarith [mul_pos hp'0 hp0]) (by linarith [mul_pos hp'n hpn])
      (by positivity) (le_trans (by positivity) ht0_ge)
  have hsq : 0 ≤ (p i0 * p' in1 - p' i0 * p in1) ^ 2 := sq_nonneg _
  have hab : 0 < p i0 * p' i0 * (p in1 * p' in1) := by positivity
  linarith

/-- Linear independence of `vecV3Fin p p'` and `vecV4Fin p p'` for `n ≥ 2` and positive tuples. -/
theorem linearIndependent_vecV34 {n : ℕ} (hn : 2 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    LinearIndependent ℝ ![vecV3Fin p p', vecV4Fin p p'] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) hg
  have en := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨n - 1, by omega⟩) hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, vecV3Fin_apply, vecV4Fin_apply] at e0 en
  have hD := ne_of_gt (boundary_weights_bounds hn hp hp').2.2.2.2
  have hg0 : g 0 * (suffixWeight p p' ⟨0, by omega⟩ * prefixWeight p p' ⟨n - 1, by omega⟩ -
      prefixWeight p p' ⟨0, by omega⟩ * suffixWeight p p' ⟨n - 1, by omega⟩) = 0 := by
    linear_combination suffixWeight p p' ⟨0, by omega⟩ * en -
      suffixWeight p p' ⟨n - 1, by omega⟩ * e0
  have hg1 : g 1 * (suffixWeight p p' ⟨0, by omega⟩ * prefixWeight p p' ⟨n - 1, by omega⟩ -
      prefixWeight p p' ⟨0, by omega⟩ * suffixWeight p p' ⟨n - 1, by omega⟩) = 0 := by
    linear_combination prefixWeight p p' ⟨n - 1, by omega⟩ * e0 -
      prefixWeight p p' ⟨0, by omega⟩ * en
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hD
  · exact (mul_eq_zero.mp hg1).resolve_right hD

/-- When `Δ_i = 0` for all `1 ≤ i ≤ n - 2`, any vector in the intersection of the hyperplanes `(5)`
(when non-proportional) or `(6)` (when proportional) that vanishes at `0` and `n - 1` is `0`. -/
theorem vanish_of_subspace56_boundary_zero {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0)
    (x : EuclideanSpace ℝ (Fin n))
    (hx0 : x ⟨0, by omega⟩ = 0) (hxn : x ⟨n - 1, by omega⟩ = 0)
    (hsub : (¬ IsProportionalFin p p' → x ∈ subspace5Fin p p') ∧
      (IsProportionalFin p p' → x ∈ subspace6Fin p)) :
    x = 0 := by
  rcases deltaAtFin_eq_zero_dichotomy (by omega) hp hp' hdelta with hprop | hmono
  · have hx6 := (mem_subspace6Fin_iff p x).mp (hsub.2 hprop)
    have hex : ∀ i, ∃ w₁ w₂ : ℝ, ∀ (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
        x ⟨i, by omega⟩ / p ⟨i, by omega⟩ =
          w₁ * (x ⟨i - 1, by omega⟩ / p ⟨i - 1, by omega⟩) +
          w₂ * (x ⟨i + 1, hi2⟩ / p ⟨i + 1, hi2⟩) := by
      intro i; by_cases hi : 1 ≤ i ∧ i + 1 < n
      · rcases scalar_convex6_of_pos (p ⟨i - 1, by omega⟩) (p ⟨i, by omega⟩)
          (p ⟨i + 1, hi.2⟩) (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 1, hi.2⟩)
          (hp _) (hp _) (hp _) (by
            have hxi := hx6 ⟨i, by omega⟩ hi.1 hi.2
            simpa only [hyperplane6AtFin_def, hyperplane6At_def,
              extendFin_lt p (by omega : i - 1 < n), extendFin_lt p (by omega : i < n),
              extendFin_lt p (by omega : i + 1 < n), extendFin_lt x (by omega : i - 1 < n),
              extendFin_lt x (by omega : i < n), extendFin_lt x (by omega : i + 1 < n)]
              using hxi) with ⟨w₁, w₂, hw⟩
        exact ⟨w₁, w₂, fun _ _ ↦ hw⟩
      · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
    choose w₁ w₂ hw using hex
    have huv := discrete_max_principle_vanish (by omega)
      (fun j ↦ extendFin x j / extendFin p j) w₁ w₂
      (by simp [extendFin_lt x (by omega : 0 < n), hx0])
      (by simp [extendFin_lt x (by omega : n - 1 < n), hxn])
      (fun i hi1 hi2 ↦ (hw i hi1 hi2).1) (fun i hi1 hi2 ↦ (hw i hi1 hi2).2.1)
      (fun i hi1 hi2 ↦ (hw i hi1 hi2).2.2.1) (fun i hi1 hi2 ↦ by
        simp only [extendFin_lt x (by omega : i - 1 < n), extendFin_lt x (by omega : i < n),
          extendFin_lt x (by omega : i + 1 < n), extendFin_lt p (by omega : i - 1 < n),
          extendFin_lt p (by omega : i < n), extendFin_lt p (by omega : i + 1 < n)]
        exact (hw i hi1 hi2).2.2.2)
    ext j; have hj0 := huv j.1 j.2
    rw [extendFin_lt x j.2, extendFin_lt p j.2] at hj0
    exact (div_eq_zero_iff.mp hj0).resolve_right (ne_of_gt (hp j))
  · have hnprop : ¬ IsProportionalFin p p' := by
      intro hprop; have h01 := hprop ⟨0, by omega⟩ ⟨1, by omega⟩
      rcases hmono with hsm | hsa
      · have hlt := hsm (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp)
        rw [div_lt_div_iff₀ (hp' _) (hp' _)] at hlt; linarith
      · have hlt := hsa (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp)
        rw [div_lt_div_iff₀ (hp' _) (hp' _)] at hlt; linarith
    have hx5 := (mem_subspace5Fin_iff p p' x).mp (hsub.1 hnprop)
    have hex : ∀ i, ∃ w₁ w₂ : ℝ, ∀ (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
        x ⟨i, by omega⟩ / p' ⟨i, by omega⟩ =
          w₁ * (x ⟨i - 1, by omega⟩ / p' ⟨i - 1, by omega⟩) +
          w₂ * (x ⟨i + 1, hi2⟩ / p' ⟨i + 1, hi2⟩) := by
      intro i; by_cases hi : 1 ≤ i ∧ i + 1 < n
      · rcases scalar_convex5_of_strict_ratios (p ⟨i - 1, by omega⟩) (p ⟨i, by omega⟩)
          (p ⟨i + 1, hi.2⟩) (p' ⟨i - 1, by omega⟩) (p' ⟨i, by omega⟩) (p' ⟨i + 1, hi.2⟩)
          (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 1, hi.2⟩)
          (hp' _) (hp' _) (hp' _) (by
            rcases hmono with hsm | hsa
            · have h1 := hsm (show (⟨i - 1, by omega⟩ : Fin n) < ⟨i, by omega⟩ by simp; omega)
              have h2 := hsm (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi.2⟩ by simp)
              rw [div_lt_div_iff₀ (hp' _) (hp' _)] at h1 h2
              exact mul_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr h1)
            · have h1 := hsa (show (⟨i - 1, by omega⟩ : Fin n) < ⟨i, by omega⟩ by simp; omega)
              have h2 := hsa (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi.2⟩ by simp)
              rw [div_lt_div_iff₀ (hp' _) (hp' _)] at h1 h2
              exact mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)) (by
            have hxi := hx5 ⟨i, by omega⟩ hi.1 hi.2
            simpa only [hyperplane5AtFin_def, hyperplane5At_def,
              extendFin_lt p (by omega : i - 1 < n), extendFin_lt p (by omega : i < n),
              extendFin_lt p (by omega : i + 1 < n), extendFin_lt p' (by omega : i - 1 < n),
              extendFin_lt p' (by omega : i < n), extendFin_lt p' (by omega : i + 1 < n),
              extendFin_lt x (by omega : i - 1 < n), extendFin_lt x (by omega : i < n),
              extendFin_lt x (by omega : i + 1 < n)] using hxi)
          with ⟨w₁, w₂, hw⟩
        exact ⟨w₁, w₂, fun _ _ ↦ hw⟩
      · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
    choose w₁ w₂ hw using hex
    have huv := discrete_max_principle_vanish (by omega)
      (fun j ↦ extendFin x j / extendFin p' j) w₁ w₂
      (by simp [extendFin_lt x (by omega : 0 < n), hx0])
      (by simp [extendFin_lt x (by omega : n - 1 < n), hxn])
      (fun i hi1 hi2 ↦ (hw i hi1 hi2).1) (fun i hi1 hi2 ↦ (hw i hi1 hi2).2.1)
      (fun i hi1 hi2 ↦ (hw i hi1 hi2).2.2.1) (fun i hi1 hi2 ↦ by
        simp only [extendFin_lt x (by omega : i - 1 < n), extendFin_lt x (by omega : i < n),
          extendFin_lt x (by omega : i + 1 < n), extendFin_lt p' (by omega : i - 1 < n),
          extendFin_lt p' (by omega : i < n), extendFin_lt p' (by omega : i + 1 < n)]
        exact (hw i hi1 hi2).2.2.2)
    ext j; have hj0 := huv j.1 j.2
    rw [extendFin_lt x j.2, extendFin_lt p' j.2] at hj0
    exact (div_eq_zero_iff.mp hj0).resolve_right (ne_of_gt (hp' j))

theorem vecV1Fin_mem_subspace6Fin {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    vecV1Fin p ∈ subspace6Fin p := by
  rw [mem_subspace6Fin_iff]; intro i hi1 hi2
  exact hyperplane6At_self (extendFin p)
    (by rw [extendFin_lt p (by omega : (i : ℕ) - 1 < n)]; exact ne_of_gt (hp _))
    (by rw [extendFin_lt p (by omega : (i : ℕ) < n)]; exact ne_of_gt (hp _))
    (by rw [extendFin_lt p (by omega : (i : ℕ) + 1 < n)]; exact ne_of_gt (hp _))

theorem eq_span_vecV34_of_subspace56 {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hv3 : vecV3Fin p p' ∈ S) (hv4 : vecV4Fin p p' ∈ S)
    (hsub : ∀ x ∈ S, (¬ IsProportionalFin p p' → x ∈ subspace5Fin p p') ∧
      (IsProportionalFin p p' → x ∈ subspace6Fin p)) :
    S = Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} := by
  apply le_antisymm
  · intro x hx
    set D := suffixWeight p p' ⟨0, by omega⟩ * prefixWeight p p' ⟨n - 1, by omega⟩ -
      prefixWeight p p' ⟨0, by omega⟩ * suffixWeight p p' ⟨n - 1, by omega⟩
    have hD : D ≠ 0 := ne_of_gt (boundary_weights_bounds (by omega) hp hp').2.2.2.2
    set α := (x ⟨n - 1, by omega⟩ * suffixWeight p p' ⟨0, by omega⟩ -
      x ⟨0, by omega⟩ * suffixWeight p p' ⟨n - 1, by omega⟩) / D
    set β := (x ⟨0, by omega⟩ * prefixWeight p p' ⟨n - 1, by omega⟩ -
      x ⟨n - 1, by omega⟩ * prefixWeight p p' ⟨0, by omega⟩) / D
    set y : EuclideanSpace ℝ (Fin n) := α • vecV3Fin p p' + β • vecV4Fin p p'
    have hy_mem : y ∈ Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} :=
      add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by simp)))
    have hyS : y ∈ S := add_mem (Submodule.smul_mem _ α hv3) (Submodule.smul_mem _ β hv4)
    have hxy : x - y = 0 := vanish_of_subspace56_boundary_zero hn hp hp' hdelta (x - y)
      (by simp only [PiLp.sub_apply, y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vecV3Fin_apply, vecV4Fin_apply]; dsimp [α, β]; field_simp [hD]; dsimp [D]; ring)
      (by simp only [PiLp.sub_apply, y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vecV3Fin_apply, vecV4Fin_apply]; dsimp [α, β]; field_simp [hD]; dsimp [D]; ring)
      (hsub (x - y) (sub_mem hx hyS))
    rwa [sub_eq_zero.mp hxy]
  · refine Submodule.span_le.mpr ?_
    rintro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption

theorem subspace5Fin_eq_span {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0)
    (hnprop : ¬ IsProportionalFin p p') :
    subspace5Fin p p' = Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} := by
  have hv3_sub : vecV3Fin p p' ∈ subspace5Fin p p' := by
    rw [mem_subspace5Fin_iff]; intro i hi1 hi2
    simp only [hyperplane5AtFin_def, extendFin_vecV3Fin]
    rw [hyperplane5At_seqPrefixWeight_iff _ _ hi1, ← deltaAtFin_eq_deltaAt_extendFin p p' hi1 hi2]
    exact hdelta i.1 hi1 hi2
  have hv4_sub : vecV4Fin p p' ∈ subspace5Fin p p' := by
    rw [eq_sub_of_add_eq' (vecV3Fin_add_vecV4Fin p p')]
    have hv1 : vecV1Fin p ∈ subspace5Fin p p' := by
      rw [mem_subspace5Fin_iff]; intro i _ _; exact hyperplane5At_left _ _ i
    have hv2 : vecV2Fin p' ∈ subspace5Fin p p' := by
      rw [mem_subspace5Fin_iff]; intro i _ _; exact hyperplane5At_right _ _ i
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hv3_sub
  exact eq_span_vecV34_of_subspace56 hn hp hp' hdelta (subspace5Fin p p') hv3_sub hv4_sub
    (fun _ hx ↦ ⟨fun _ ↦ hx, fun hprop ↦ absurd hprop hnprop⟩)

theorem subspace6Fin_eq_span {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0)
    (hprop : IsProportionalFin p p') :
    subspace6Fin p = Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} := by
  set c := p' ⟨0, by omega⟩ / p ⟨0, by omega⟩
  have hprop_c : ∀ j : ℕ, extendFin p' j = c * extendFin p j := by
    intro j; by_cases hj : j < n
    · rw [extendFin_lt p' hj, extendFin_lt p hj]
      have h := hprop ⟨0, by omega⟩ ⟨j, hj⟩
      dsimp [c]; field_simp [ne_of_gt (hp ⟨0, by omega⟩)]; linarith
    · rw [extendFin_ge p' (Nat.not_lt.mp hj), extendFin_ge p (Nat.not_lt.mp hj), mul_zero]
  have hv1_sub : vecV1Fin p ∈ subspace6Fin p := vecV1Fin_mem_subspace6Fin hp
  have hv3_sub : vecV3Fin p p' ∈ subspace6Fin p := by
    rw [mem_subspace6Fin_iff]; intro i hi1 hi2
    simp only [hyperplane6AtFin_def, extendFin_vecV3Fin]
    exact hyperplane6At_seqPrefixWeight_of_proportional (extendFin p) (extendFin p') hi1
      (by rw [extendFin_lt p (by omega : (i : ℕ) - 1 < n)]; exact ne_of_gt (hp _))
      (by rw [extendFin_lt p (by omega : (i : ℕ) < n)]; exact ne_of_gt (hp _))
      (by rw [extendFin_lt p (by omega : (i : ℕ) + 1 < n)]; exact ne_of_gt (hp _)) c hprop_c
  have hv4_sub : vecV4Fin p p' ∈ subspace6Fin p := by
    have hv2 : vecV2Fin p' = c • vecV1Fin p := by
      ext j; have h := hprop_c j.1
      rw [extendFin_lt p' j.2, extendFin_lt p j.2] at h; simp [h]
    rw [eq_sub_of_add_eq' (vecV3Fin_add_vecV4Fin p p'), hv2]
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1_sub)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv1_sub))) hv3_sub
  exact eq_span_vecV34_of_subspace56 hn hp hp' hdelta (subspace6Fin p) hv3_sub hv4_sub
    (fun _ hx ↦ ⟨fun hnprop ↦ absurd hprop hnprop, fun _ ↦ hx⟩)

theorem finrank_span_vecV34 {n : ℕ} (hn : 2 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    Module.finrank ℝ (Submodule.span ℝ ({vecV3Fin p p', vecV4Fin p p'} :
      Set (EuclideanSpace ℝ (Fin n)))) = 2 := by
  have hrange : ({vecV3Fin p p', vecV4Fin p p'} : Set (EuclideanSpace ℝ (Fin n))) =
      Set.range ![vecV3Fin p p', vecV4Fin p p'] := by ext x; simp [or_comm]
  rw [hrange, finrank_span_eq_card (linearIndependent_vecV34 hn hp hp'), Fintype.card_fin]

/-- **Proposition 2(b)** (`main.tex`, lines 340–342, 363–388): when `n ≥ 4` and all `Δ_i = 0`,
`AreaAttainableFin n p p' = OpenAngle v₃ v₄`, a `2`-dimensional open angle contained in the
`2`-dimensional plane cut out by `n - 2` linearly independent hyperplanes `(5)` (when `p` and `p'`
are not proportional) or `(6)` (when `p` and `p'` are proportional). -/
theorem prop_two_b {n : ℕ} (hn : 4 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0) :
    AreaAttainableFin n p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p') ∧
    LinearIndependent ℝ ![vecV3Fin p p', vecV4Fin p p'] ∧
    (¬ IsProportionalFin p p' →
      LinearIndependent ℝ
        (fun i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} ↦ hyperplane5FormFin p p' i.1) ∧
      AreaAttainableFin n p p' ⊆ (subspace5Fin p p' : Set (EuclideanSpace ℝ (Fin n))) ∧
      subspace5Fin p p' = Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} ∧
      Module.finrank ℝ (subspace5Fin p p') = 2) ∧
    (IsProportionalFin p p' →
      LinearIndependent ℝ
        (fun i : {i : Fin n // 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < n} ↦ hyperplane6FormFin p i.1) ∧
      AreaAttainableFin n p p' ⊆ (subspace6Fin p : Set (EuclideanSpace ℝ (Fin n))) ∧
      subspace6Fin p = Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} ∧
      Module.finrank ℝ (subspace6Fin p) = 2) := by
  have : NeZero n := ⟨by omega⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set in1 : Fin n := ⟨n - 1, by omega⟩
  rcases boundary_weights_bounds (by omega) hp hp' with ⟨hs0, htn, ht0_ge, hsn_ge, hD_pos⟩
  set D := suffixWeight p p' i0 * prefixWeight p p' in1 -
    prefixWeight p p' i0 * suffixWeight p p' in1
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hvec_in (v : EuclideanSpace ℝ (Fin n)) (hv_pos : ∀ j, 0 < v j)
      (hnum1 : 0 < v in1 * (p i0 * p' in1 + p' i0 * p in1 + p' i0 * p i0) -
        v i0 * (p in1 * p' in1))
      (hnum2 : 0 < v i0 * (p in1 * p' i0 + p' in1 * p i0 + p' in1 * p in1) -
        v in1 * (p i0 * p' i0))
      (hv5 : ¬ IsProportionalFin p p' → v ∈ subspace5Fin p p')
      (hv6 : IsProportionalFin p p' → v ∈ subspace6Fin p) :
      v ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
    set α := (v in1 * suffixWeight p p' i0 - v i0 * suffixWeight p p' in1) / D
    set β := (v i0 * prefixWeight p p' in1 - v in1 * prefixWeight p p' i0) / D
    have hvn := hv_pos in1; have hv0 := hv_pos i0
    have hm1 := mul_le_mul_of_nonneg_left ht0_ge (le_of_lt hvn)
    have hm2 := mul_le_mul_of_nonneg_left hsn_ge (le_of_lt hv0)
    refine ⟨α, β, div_pos (by rw [htn]; linarith) hD_pos,
      div_pos (by rw [hs0]; linarith) hD_pos, ?_⟩
    set d : EuclideanSpace ℝ (Fin n) := v - (α • vecV3Fin p p' + β • vecV4Fin p p')
    have hd0 : d = 0 := vanish_of_subspace56_boundary_zero hn hp hp' hdelta d
      (by simp only [d, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vecV3Fin_apply, vecV4Fin_apply]
          dsimp [α, β, i0, in1]; field_simp [hD_ne]; dsimp [D, i0, in1]; ring)
      (by simp only [d, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vecV3Fin_apply, vecV4Fin_apply]
          dsimp [α, β, i0, in1]; field_simp [hD_ne]; dsimp [D, i0, in1]; ring)
      ⟨fun hnprop ↦ by
        have hsp := subspace5Fin_eq_span hn hp hp' hdelta hnprop
        rw [hsp] at hv5 ⊢
        exact sub_mem (hv5 hnprop)
          (add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ β (Submodule.subset_span (by simp)))),
       fun hprop ↦ by
        have hsp := subspace6Fin_eq_span hn hp hp' hdelta hprop
        rw [hsp] at hv6 ⊢
        exact sub_mem (hv6 hprop)
          (add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ β (Submodule.subset_span (by simp))))⟩
    exact sub_eq_zero.mp hd0
  have hp0 := hp i0; have hpn := hp in1
  have hp'0 := hp' i0; have hp'n := hp' in1
  have hv1_in : vecV1Fin p ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') :=
    hvec_in (vecV1Fin p) hp
      (by simp only [vecV1Fin_apply]
          have hdiff : p in1 * (p i0 * p' in1 + p' i0 * p in1 + p' i0 * p i0) -
              p i0 * (p in1 * p' in1) = p in1 * p' i0 * (p in1 + p i0) := by ring
          rw [hdiff]; positivity)
      (by simp only [vecV1Fin_apply]
          have hdiff : p i0 * (p in1 * p' i0 + p' in1 * p i0 + p' in1 * p in1) -
              p in1 * (p i0 * p' i0) = p i0 * p' in1 * (p i0 + p in1) := by ring
          rw [hdiff]; positivity)
      (fun _ ↦ by rw [mem_subspace5Fin_iff]; intro i _ _; exact hyperplane5At_left _ _ i)
      (fun _ ↦ vecV1Fin_mem_subspace6Fin hp)
  have hv2_in : vecV2Fin p' ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') :=
    hvec_in (vecV2Fin p') hp'
      (by simp only [vecV2Fin_apply]
          have hdiff : p' in1 * (p i0 * p' in1 + p' i0 * p in1 + p' i0 * p i0) -
              p' i0 * (p in1 * p' in1) = p' in1 * (p i0 * p' in1 + p' i0 * p i0) := by ring
          rw [hdiff]; positivity)
      (by simp only [vecV2Fin_apply]
          have hdiff : p' i0 * (p in1 * p' i0 + p' in1 * p i0 + p' in1 * p in1) -
              p' in1 * (p i0 * p' i0) = p' i0 * (p in1 * p' i0 + p' in1 * p in1) := by ring
          rw [hdiff]; positivity)
      (fun _ ↦ by rw [mem_subspace5Fin_iff]; intro i _ _; exact hyperplane5At_right _ _ i)
      (fun hprop ↦ by
        have hsp := subspace6Fin_eq_span hn hp hp' hdelta hprop
        have hP : ∑ j : Fin n, p j ≠ 0 :=
          ne_of_gt (Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩)
        have heq : vecV2Fin p' = (∑ j : Fin n, p j)⁻¹ •
            (vecV3Fin p p' + vecV4Fin p p' - (∑ j : Fin n, p' j) • vecV1Fin p) := by
          rw [vecV3Fin_add_vecV4Fin p p', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hP,
            one_smul]
        rw [hsp, heq]
        have hv1_mem : vecV1Fin p ∈ Submodule.span ℝ {vecV3Fin p p', vecV4Fin p p'} :=
          hsp ▸ vecV1Fin_mem_subspace6Fin hp
        exact Submodule.smul_mem _ _ (sub_mem (add_mem (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ hv1_mem)))
  have heq_angle : AreaAttainableFin n p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p') :=
    Set.Subset.antisymm (areaAttainableFin_subset_openAngle_of_endpoints hp hp' hv1_in hv2_in)
      (openAngle_vecV3Fin_vecV4Fin_subset hp hp')
  have hangle_sub_span : OpenAngle (vecV3Fin p p') (vecV4Fin p p') ⊆
      (Submodule.span ℝ ({vecV3Fin p p', vecV4Fin p p'} :
        Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨a, b, _, _, rfl⟩
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  refine ⟨heq_angle, linearIndependent_vecV34 (by omega) hp hp', ?_, ?_⟩
  · intro hnprop
    have hsp := subspace5Fin_eq_span hn hp hp' hdelta hnprop
    exact ⟨linearIndependent_hyperplane5FormFin hn hp hp' hdelta hnprop,
      by rw [heq_angle, hsp]; exact hangle_sub_span, hsp,
      by rw [hsp]; exact finrank_span_vecV34 (by omega) hp hp'⟩
  · intro hprop
    have hsp := subspace6Fin_eq_span hn hp hp' hdelta hprop
    exact ⟨linearIndependent_hyperplane6FormFin hp,
      by rw [heq_angle, hsp]; exact hangle_sub_span, hsp,
      by rw [hsp]; exact finrank_span_vecV34 (by omega) hp hp'⟩

end Papers.arxiv_2305_13070
