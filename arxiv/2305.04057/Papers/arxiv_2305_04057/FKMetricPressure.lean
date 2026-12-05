module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.BirkhoffSum.Basic
public import Papers.arxiv_2305_04057.Common
public import Papers.arxiv_2305_04057.PseudoOrbits

/-!
# Topological Pressure for the Feldman–Katok Metric

Formalization of Section 3 of Fangzhou Cai, *Feldman-Katok pseudo-orbits and topological
pressure* (`arXiv:2305.04057`): finite $(n, \delta)$-matches, the edit-type discrepancy
$\bar{f}_{n,\delta}$, the Feldman–Katok pseudometric $d_{FK_n}$, $FK$-$(n, \varepsilon)$
spanning and separated partition sums, the Feldman–Katok topological pressure $PFK(X, T, f)$,
equality of spanning and separated definitions (Lemma 3.1), equality with classical topological
pressure $PFK(X, T, f) = P(X, T, f)$ (Theorem 3.2), and the lower-bound comparison
(Remark 3.3), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_04057.IsFKMatch`, `Papers.arxiv_2305_04057.fbarDist`,
  `Papers.arxiv_2305_04057.fkDist`: $(n, \delta)$-matches, $\bar{f}_{n,\delta}$, and the
  Feldman–Katok pseudometric $d_{FK_n}$, with symmetry, triangle inequality, and comparison
  `fkDist_le_bowenDist`.
- `Papers.arxiv_2305_04057.IsFKSpanning`, `Papers.arxiv_2305_04057.IsFKSeparated`,
  `Papers.arxiv_2305_04057.fkSpanSum`, `Papers.arxiv_2305_04057.fkSepSum`,
  `Papers.arxiv_2305_04057.pfk`: Feldman–Katok spanning/separated partition sums and pressure.
- `Papers.arxiv_2305_04057.pfk_eq_sep`: Lemma 3.1, separated-set characterization of $PFK$.
- `Papers.arxiv_2305_04057.pfk_eq_topologicalPressure`: Theorem 3.2, equality
  $PFK(X, T, f) = P(X, T, f)$ on compact metric dynamical systems.
- `Papers.arxiv_2305_04057.pfk_le_topologicalPressure`: Remark 3.3, lower-bound inequality
  $PFK(X, T, f) \le P(X, T, f)$.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2305.04057`):
- $(n, \delta)$-matches, $\bar{f}_{n,\delta}$, and $d_{FK_n}$: `IsFKMatch`, `fbarDist`, `fkDist`,
  `fkDist_nonneg`, `fkDist_self`, `fkDist_comm`, `fkDist_triangle`, `fkDist_le_bowenDist`.
- $FK$-$(n, \varepsilon)$ spanning/separated sets and $PFK$: `IsFKSpanning`, `IsFKSeparated`,
  `fkSpanSum`, `fkSepSum`, `pfk`, `tendsto_expGrowthSup_fkSpanSum_eq_pfk`.
- Lemma 3.1: `pfk_eq_sep`, `tendsto_expGrowthSup_fkSepSum_eq_pfk`.
- Theorem 3.2: `pfk_eq_topologicalPressure`.
- Remark 3.3: `pfk_le_topologicalPressure`.

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section FeldmanKatokMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- An $(n, \delta)$-match of length $k$ between $x$ and $y$: strictly increasing index maps
$i, j : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$ with $\mathrm{dist}(T^{i_t} x, T^{j_t} y) < \delta$
for all $t : \mathrm{Fin}\, k$. -/
def IsFKMatch (T : X → X) (n : ℕ) (δ : ℝ) (k : ℕ) (x y : X) : Prop :=
  ∃ (i j : Fin k → Fin n), StrictMono i ∧ StrictMono j ∧
    ∀ t : Fin k, dist (T^[(i t : ℕ)] x) (T^[(j t : ℕ)] y) < δ

/-- Definitional unfolding of `IsFKMatch`. -/
lemma isFKMatch_def (T : X → X) (n : ℕ) (δ : ℝ) (k : ℕ) (x y : X) :
    IsFKMatch T n δ k x y =
      ∃ (i j : Fin k → Fin n), StrictMono i ∧ StrictMono j ∧
        ∀ t : Fin k, dist (T^[(i t : ℕ)] x) (T^[(j t : ℕ)] y) < δ := rfl

/-- Characterization of `IsFKMatch`. -/
@[simp, grind =]
lemma isFKMatch_iff {T : X → X} {n : ℕ} {δ : ℝ} {k : ℕ} {x y : X} :
    IsFKMatch T n δ k x y ↔
      ∃ (i j : Fin k → Fin n), StrictMono i ∧ StrictMono j ∧
        ∀ t : Fin k, dist (T^[(i t : ℕ)] x) (T^[(j t : ℕ)] y) < δ := Iff.rfl

/-- Every pair admits an empty $(n, \delta)$-match of length $0$. -/
lemma isFKMatch_zero (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    IsFKMatch T n δ 0 x y :=
  ⟨Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun t ↦ Fin.elim0 t⟩

/-- Any $(n, \delta)$-match of length $k$ satisfies $k \le n$. -/
lemma isFKMatch_le {T : X → X} {n : ℕ} {δ : ℝ} {k : ℕ} {x y : X}
    (h : IsFKMatch T n δ k x y) : k ≤ n := by
  obtain ⟨i, _, hi, _, _⟩ := h
  simpa using Fintype.card_le_of_injective i hi.injective

/-- Self-match of full length $n$ whenever $\delta > 0$. -/
lemma isFKMatch_self (T : X → X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    IsFKMatch T n δ n x x :=
  ⟨id, id, strictMono_id, strictMono_id, fun _ ↦ by simpa using hδ⟩

/-- Symmetry of $(n, \delta)$-matches. -/
lemma isFKMatch_symm {T : X → X} {n : ℕ} {δ : ℝ} {k : ℕ} {x y : X}
    (h : IsFKMatch T n δ k x y) : IsFKMatch T n δ k y x := by
  obtain ⟨i, j, hi, hj, hdist⟩ := h
  exact ⟨j, i, hj, hi, fun t ↦ by rw [dist_comm]; exact hdist t⟩

/-- Monotonicity of $(n, \delta)$-matches in $\delta$. -/
lemma isFKMatch_mono_delta {T : X → X} {n : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {k : ℕ} {x y : X}
    (h : IsFKMatch T n δ₁ k x y) : IsFKMatch T n δ₂ k x y := by
  obtain ⟨i, j, hi, hj, hdist⟩ := h
  exact ⟨i, j, hi, hj, fun t ↦ (hdist t).trans_le hδ⟩

private noncomputable def maxFKMatchLen (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) : ℕ := by
  classical
  exact Finset.sup (Finset.filter (fun k ↦ IsFKMatch T n δ k x y) (Finset.range (n + 1))) id

private lemma maxFKMatchLen_le (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    maxFKMatchLen T n δ x y ≤ n := by
  classical
  unfold maxFKMatchLen
  refine Finset.sup_le fun k hk ↦ ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

private lemma isFKMatch_maxFKMatchLen (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    IsFKMatch T n δ (maxFKMatchLen T n δ x y) x y := by
  classical
  let S := Finset.filter (fun k ↦ IsFKMatch T n δ k x y) (Finset.range (n + 1))
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), isFKMatch_zero T n δ x y⟩
  obtain ⟨k, hkS, hkeq⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hmatch : IsFKMatch T n δ k x y := (Finset.mem_filter.mp hkS).2
  have hsup : maxFKMatchLen T n δ x y = k := by
    unfold maxFKMatchLen
    exact hkeq
  rwa [hsup]

private lemma le_maxFKMatchLen {T : X → X} {n : ℕ} {δ : ℝ} {k : ℕ} {x y : X}
    (h : IsFKMatch T n δ k x y) : k ≤ maxFKMatchLen T n δ x y := by
  classical
  unfold maxFKMatchLen
  have hkS : k ∈ Finset.filter (fun r ↦ IsFKMatch T n δ r x y) (Finset.range (n + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isFKMatch_le h)), h⟩
  exact Finset.le_sup (f := id) hkS

/-- The normalized $(n, \delta)$-match discrepancy $\bar{f}_{n,\delta}(x, y)$. -/
noncomputable def fbarDist (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) : ℝ := by
  classical
  exact if n = 0 then 0 else
    1 - ((Finset.sup (Finset.filter (fun k ↦ IsFKMatch T n δ k x y) (Finset.range (n + 1)))
      id : ℕ) : ℝ) / (n : ℝ)

/-- Definitional unfolding of `fbarDist`. -/
lemma fbarDist_def (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    fbarDist T n δ x y = by
      classical
      exact if n = 0 then 0 else
        1 - ((Finset.sup (Finset.filter (fun k ↦ IsFKMatch T n δ k x y) (Finset.range (n + 1)))
          id : ℕ) : ℝ) / (n : ℝ) := rfl

private lemma fbarDist_eq_maxFKMatchLen (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    fbarDist T n δ x y = if n = 0 then 0 else
      1 - ((maxFKMatchLen T n δ x y : ℕ) : ℝ) / (n : ℝ) := by
  classical
  unfold fbarDist maxFKMatchLen
  rfl

/-- At horizon $n = 0$, $\bar{f}_{0,\delta}(x, y) = 0$. -/
@[simp]
lemma fbarDist_zero (T : X → X) (δ : ℝ) (x y : X) :
    fbarDist T 0 δ x y = 0 := by
  simp [fbarDist_eq_maxFKMatchLen]

/-- Nonnegativity of $\bar{f}_{n,\delta}(x, y)$. -/
lemma fbarDist_nonneg (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    0 ≤ fbarDist T n δ x y := by
  rw [fbarDist_eq_maxFKMatchLen]
  split_ifs with hn
  · exact le_rfl
  · have hle : ((maxFKMatchLen T n δ x y : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (maxFKMatchLen_le T n δ x y)
    have hdiv : ((maxFKMatchLen T n δ x y : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hle (Nat.cast_nonneg n)
    linarith

/-- Upper bound $\bar{f}_{n,\delta}(x, y) \le 1$. -/
lemma fbarDist_le_one (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    fbarDist T n δ x y ≤ 1 := by
  rw [fbarDist_eq_maxFKMatchLen]
  split_ifs with hn
  · exact zero_le_one
  · have hdiv : 0 ≤ ((maxFKMatchLen T n δ x y : ℕ) : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith

/-- Vanishing of $\bar{f}_{n,\delta}(x, x)$ for $\delta > 0$. -/
lemma fbarDist_self (T : X → X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    fbarDist T n δ x x = 0 := by
  rw [fbarDist_eq_maxFKMatchLen]
  split_ifs with hn
  · rfl
  · have heq : maxFKMatchLen T n δ x x = n :=
      le_antisymm (maxFKMatchLen_le T n δ x x) (le_maxFKMatchLen (isFKMatch_self T n hδ x))
    rw [heq, _root_.div_self (Nat.cast_ne_zero.mpr hn)]
    norm_num

/-- Symmetry of $\bar{f}_{n,\delta}(x, y)$. -/
lemma fbarDist_comm (T : X → X) (n : ℕ) (δ : ℝ) (x y : X) :
    fbarDist T n δ x y = fbarDist T n δ y x := by
  rw [fbarDist_eq_maxFKMatchLen, fbarDist_eq_maxFKMatchLen]
  split_ifs
  · rfl
  · have heq : maxFKMatchLen T n δ x y = maxFKMatchLen T n δ y x :=
      le_antisymm (le_maxFKMatchLen (isFKMatch_symm (isFKMatch_maxFKMatchLen T n δ x y)))
        (le_maxFKMatchLen (isFKMatch_symm (isFKMatch_maxFKMatchLen T n δ y x)))
    rw [heq]

/-- Antitonicity of $\bar{f}_{n,\delta}(x, y)$ in $\delta$. -/
lemma fbarDist_antitone_delta (T : X → X) (n : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x y : X) :
    fbarDist T n δ₂ x y ≤ fbarDist T n δ₁ x y := by
  rw [fbarDist_eq_maxFKMatchLen, fbarDist_eq_maxFKMatchLen]
  split_ifs
  · exact le_rfl
  · have hle : ((maxFKMatchLen T n δ₁ x y : ℕ) : ℝ) ≤ ((maxFKMatchLen T n δ₂ x y : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_maxFKMatchLen (isFKMatch_mono_delta hδ
        (isFKMatch_maxFKMatchLen T n δ₁ x y)))
    have hdiv : ((maxFKMatchLen T n δ₁ x y : ℕ) : ℝ) / (n : ℝ) ≤
        ((maxFKMatchLen T n δ₂ x y : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
    linarith

/-- Extracting a high-density $(n, \delta)$-match from $\bar{f}_{n,\delta}(x, y) < \eta$
when $0 < n$. -/
lemma exists_isFKMatch_of_fbarDist_lt {T : X → X} {n : ℕ} (hn : 0 < n) {δ η : ℝ} {x y : X}
    (h : fbarDist T n δ x y < η) :
    ∃ k : ℕ, (1 - η) * (n : ℝ) < (k : ℝ) ∧ IsFKMatch T n δ k x y := by
  rw [fbarDist_eq_maxFKMatchLen, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne'] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨maxFKMatchLen T n δ x y, ?_, isFKMatch_maxFKMatchLen T n δ x y⟩
  have h1 : 1 - η < ((maxFKMatchLen T n δ x y : ℕ) : ℝ) / (n : ℝ) := by linarith
  rwa [lt_div_iff₀ hn_pos] at h1

/-- Upper bound $\bar{f}_{n,\delta}(x, y) < \eta$ from an $(n, \delta)$-match of length
$k > (1 - \eta) n$ when $0 < n$. -/
lemma fbarDist_lt_of_isFKMatch {T : X → X} {n : ℕ} (hn : 0 < n) {δ η : ℝ} {k : ℕ} {x y : X}
    (hk : (1 - η) * (n : ℝ) < (k : ℝ)) (hmatch : IsFKMatch T n δ k x y) :
    fbarDist T n δ x y < η := by
  rw [fbarDist_eq_maxFKMatchLen, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : (k : ℝ) ≤ ((maxFKMatchLen T n δ x y : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_maxFKMatchLen hmatch)
  have hdiv : 1 - η < ((maxFKMatchLen T n δ x y : ℕ) : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    exact hk.trans_le hle
  linarith

/-- The $n$-th Feldman–Katok pseudometric
$d_{FK_n}(x, y) = \inf \{\delta > 0 : \bar{f}_{n,\delta}(x, y) < \delta\}$. -/
noncomputable def fkDist (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ fbarDist T n δ x y < δ}

/-- Definitional unfolding of `fkDist`. -/
lemma fkDist_def (T : X → X) (n : ℕ) (x y : X) :
    fkDist T n x y = sInf {δ : ℝ | 0 < δ ∧ fbarDist T n δ x y < δ} := rfl

private lemma fkDist_set_nonempty (T : X → X) (n : ℕ) (x y : X) :
    {δ : ℝ | 0 < δ ∧ fbarDist T n δ x y < δ}.Nonempty :=
  ⟨2, by norm_num, (fbarDist_le_one T n 2 x y).trans_lt (by norm_num)⟩

private lemma fkDist_set_bddBelow (T : X → X) (n : ℕ) (x y : X) :
    BddBelow {δ : ℝ | 0 < δ ∧ fbarDist T n δ x y < δ} :=
  ⟨0, fun _ hδ ↦ hδ.1.le⟩

/-- Nonnegativity of `fkDist`. -/
lemma fkDist_nonneg (T : X → X) (n : ℕ) (x y : X) :
    0 ≤ fkDist T n x y :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.1.le

/-- Zero self-distance for `fkDist`. -/
@[simp]
lemma fkDist_self (T : X → X) (n : ℕ) (x : X) :
    fkDist T n x x = 0 := by
  refine le_antisymm ?_ (fkDist_nonneg T n x x)
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  have hmem : δ ∈ {r : ℝ | 0 < r ∧ fbarDist T n r x x < r} := by
    refine ⟨hδ, ?_⟩
    rw [fbarDist_self T n hδ x]
    exact hδ
  exact csInf_le (fkDist_set_bddBelow T n x x) hmem

/-- At horizon $n = 0$, $d_{FK_0}(x, y) = 0$. -/
@[simp]
lemma fkDist_zero (T : X → X) (x y : X) :
    fkDist T 0 x y = 0 := by
  refine le_antisymm ?_ (fkDist_nonneg T 0 x y)
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  exact csInf_le (fkDist_set_bddBelow T 0 x y) ⟨hδ, by simp [hδ]⟩

/-- Symmetry of `fkDist`. -/
lemma fkDist_comm (T : X → X) (n : ℕ) (x y : X) :
    fkDist T n x y = fkDist T n y x := by
  simp only [fkDist_def, fbarDist_comm T n _ x y]

private lemma isFKMatch_trans {T : X → X} {n : ℕ} {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ} {x y z : X}
    (h₁ : IsFKMatch T n δ₁ k₁ x y) (h₂ : IsFKMatch T n δ₂ k₂ y z) :
    ∃ k : ℕ, k₁ + k₂ ≤ n + k ∧ IsFKMatch T n (δ₁ + δ₂) k x z := by
  classical
  obtain ⟨i₁, j₁, hi₁, hj₁, hd₁⟩ := h₁
  obtain ⟨i₂, j₂, hi₂, hj₂, hd₂⟩ := h₂
  let A₁ : Finset (Fin n) := Finset.univ.image j₁
  let A₂ : Finset (Fin n) := Finset.univ.image i₂
  let I : Finset (Fin n) := A₁ ∩ A₂
  have hA₁_card : A₁.card = k₁ := by
    rw [Finset.card_image_of_injective _ hj₁.injective, Finset.card_fin]
  have hA₂_card : A₂.card = k₂ := by
    rw [Finset.card_image_of_injective _ hi₂.injective, Finset.card_fin]
  have hunion : (A₁ ∪ A₂).card ≤ n := by
    simpa using Finset.card_le_univ (A₁ ∪ A₂)
  have hcard_ineq : k₁ + k₂ ≤ n + I.card := by
    have h := Finset.card_union_add_card_inter A₁ A₂
    have hI : I.card = (A₁ ∩ A₂).card := rfl
    omega
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hex₁ : ∀ m : I, ∃ t : Fin k₁, j₁ t = m.1 := fun m ↦ by
    have hmA₁ : m.1 ∈ A₁ := (Finset.mem_inter.mp m.2).1
    rcases Finset.mem_image.mp hmA₁ with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  have hex₂ : ∀ m : I, ∃ t : Fin k₂, i₂ t = m.1 := fun m ↦ by
    have hmA₂ : m.1 ∈ A₂ := (Finset.mem_inter.mp m.2).2
    rcases Finset.mem_image.mp hmA₂ with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  choose t₁ ht₁ using hex₁
  choose t₂ ht₂ using hex₂
  let i : Fin I.card → Fin n := fun r ↦ i₁ (t₁ (e r))
  let j : Fin I.card → Fin n := fun r ↦ j₂ (t₂ (e r))
  have ht₁_mono : StrictMono fun r : Fin I.card ↦ t₁ (e r) := fun a b hab ↦ by
    have her : (e a).1 < (e b).1 := e.lt_iff_lt.mpr hab
    rw [← ht₁ (e a), ← ht₁ (e b)] at her
    by_contra hle
    exact not_lt_of_ge (hj₁.monotone (not_lt.mp hle)) her
  have ht₂_mono : StrictMono fun r : Fin I.card ↦ t₂ (e r) := fun a b hab ↦ by
    have her : (e a).1 < (e b).1 := e.lt_iff_lt.mpr hab
    rw [← ht₂ (e a), ← ht₂ (e b)] at her
    by_contra hle
    exact not_lt_of_ge (hi₂.monotone (not_lt.mp hle)) her
  refine ⟨I.card, hcard_ineq, i, j, hi₁.comp ht₁_mono, hj₂.comp ht₂_mono, fun r ↦ ?_⟩
  have hmid : j₁ (t₁ (e r)) = i₂ (t₂ (e r)) := (ht₁ (e r)).trans (ht₂ (e r)).symm
  dsimp only [i, j]
  calc dist (T^[(i₁ (t₁ (e r)) : ℕ)] x) (T^[(j₂ (t₂ (e r)) : ℕ)] z)
      ≤ dist (T^[(i₁ (t₁ (e r)) : ℕ)] x) (T^[(j₁ (t₁ (e r)) : ℕ)] y) +
          dist (T^[(i₂ (t₂ (e r)) : ℕ)] y) (T^[(j₂ (t₂ (e r)) : ℕ)] z) := by
        rw [hmid]
        exact dist_triangle _ _ _
    _ < δ₁ + δ₂ := add_lt_add (hd₁ (t₁ (e r))) (hd₂ (t₂ (e r)))

/-- Triangle inequality for the Feldman–Katok pseudometric `fkDist`. -/
lemma fkDist_triangle (T : X → X) (n : ℕ) (x y z : X) :
    fkDist T n x z ≤ fkDist T n x y + fkDist T n y z := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let S₁ := {δ : ℝ | 0 < δ ∧ fbarDist T n δ x y < δ}
    let S₂ := {δ : ℝ | 0 < δ ∧ fbarDist T n δ y z < δ}
    have hpair : ∀ δ₁ ∈ S₁, ∀ δ₂ ∈ S₂, fkDist T n x z ≤ δ₁ + δ₂ := by
      intro δ₁ ⟨hδ₁_pos, hδ₁_lt⟩ δ₂ ⟨hδ₂_pos, hδ₂_lt⟩
      obtain ⟨k₁, hk₁, hm₁⟩ := exists_isFKMatch_of_fbarDist_lt hn_pos hδ₁_lt
      obtain ⟨k₂, hk₂, hm₂⟩ := exists_isFKMatch_of_fbarDist_lt hn_pos hδ₂_lt
      obtain ⟨k, hcard, hm⟩ := isFKMatch_trans hm₁ hm₂
      have hk_gt : (1 - (δ₁ + δ₂)) * (n : ℝ) < (k : ℝ) := by
        have hcast : (k₁ : ℝ) + (k₂ : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hcard
        linarith
      have hmem : δ₁ + δ₂ ∈ {δ : ℝ | 0 < δ ∧ fbarDist T n δ x z < δ} :=
        ⟨add_pos hδ₁_pos hδ₂_pos, fbarDist_lt_of_isFKMatch hn_pos hk_gt hm⟩
      exact csInf_le (fkDist_set_bddBelow T n x z) hmem
    have h1 : ∀ δ₂ ∈ S₂, fkDist T n x z - δ₂ ≤ fkDist T n x y := by
      intro δ₂ hδ₂
      refine le_csInf (fkDist_set_nonempty T n x y) fun δ₁ hδ₁ ↦ ?_
      linarith [hpair δ₁ hδ₁ δ₂ hδ₂]
    have h2 : fkDist T n x z - fkDist T n x y ≤ fkDist T n y z := by
      refine le_csInf (fkDist_set_nonempty T n y z) fun δ₂ hδ₂ ↦ ?_
      linarith [h1 δ₂ hδ₂]
    linarith

/-- The Feldman–Katok pseudometric is bounded above by the Bowen pseudometric:
$d_{FK_n}(x, y) \le d_n(x, y)$. -/
lemma fkDist_le_bowenDist (T : X → X) (n : ℕ) (x y : X) :
    fkDist T n x y ≤ Dynamics.bowenDist T n x y := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
    have hδ_pos : 0 < δ := (Dynamics.bowenDist_nonneg T (m + 1) x y).trans_lt hδ
    have hmatch : IsFKMatch T (m + 1) δ (m + 1) x y := by
      refine ⟨id, id, strictMono_id, strictMono_id, fun t ↦ ?_⟩
      have hle : dist (T^[(t : ℕ)] x) (T^[(t : ℕ)] y) ≤ Dynamics.bowenDist T (m + 1) x y := by
        rw [Dynamics.bowenDist_succ]
        exact Finset.le_sup' (fun r : Fin (m + 1) ↦ dist (T^[(r : ℕ)] x) (T^[(r : ℕ)] y))
          (Finset.mem_univ t)
      exact hle.trans_lt hδ
    have hmem : δ ∈ {r : ℝ | 0 < r ∧ fbarDist T (m + 1) r x y < r} :=
      ⟨hδ_pos, fbarDist_lt_of_isFKMatch (Nat.succ_pos m) (by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        nlinarith) hmatch⟩
    exact csInf_le (fkDist_set_bddBelow T (m + 1) x y) hmem

/-- Extracting an $(n, \eta)$-match of density $> 1 - \eta$ from $d_{FK_n}(x, y) < \eta$
when $0 < n$. -/
lemma exists_isFKMatch_of_fkDist_lt {T : X → X} {n : ℕ} (hn : 0 < n) {x y : X} {η : ℝ}
    (h : fkDist T n x y < η) :
    ∃ k : ℕ, (1 - η) * (n : ℝ) < (k : ℝ) ∧ IsFKMatch T n η k x y := by
  obtain ⟨δ, ⟨_, hδ_lt⟩, hδ_η⟩ :=
    exists_lt_of_csInf_lt (fkDist_set_nonempty T n x y) h
  obtain ⟨k, hk, hm⟩ := exists_isFKMatch_of_fbarDist_lt hn hδ_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨k, ?_, isFKMatch_mono_delta hδ_η.le hm⟩
  nlinarith

end FeldmanKatokMetric

section FKPressureAndLemma31

variable {X : Type*} [PseudoMetricSpace X]

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ η : ℝ, 0 < η → a ≤ b + (η : EReal)) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  · rcases eq_or_ne b ⊥ with rfl | hb_bot
    · simpa using h 1 zero_lt_one
    · lift b to ℝ using ⟨hb_top, hb_bot⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hnot
      have hpos : 0 < r - b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr1)
      have hle := h (r - b) hpos
      rw [← EReal.coe_add, add_sub_cancel] at hle
      exact not_le_of_gt hr2 hle

/-- $FK$-$(n, \varepsilon)$-spanning predicate on $X$: every $x \in X$ lies within $d_{FK_n} \le
\varepsilon$ of some $y \in F$. -/
def IsFKSpanning (T : X → X) (n : ℕ) (ε : ℝ) (F : Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F, fkDist T n x y ≤ ε

/-- Definitional unfolding of `IsFKSpanning`. -/
lemma isFKSpanning_def (T : X → X) (n : ℕ) (ε : ℝ) (F : Set X) :
    IsFKSpanning T n ε F = (∀ x : X, ∃ y ∈ F, fkDist T n x y ≤ ε) := rfl

/-- Characterization of `IsFKSpanning`. -/
@[simp, grind =]
lemma isFKSpanning_iff {T : X → X} {n : ℕ} {ε : ℝ} {F : Set X} :
    IsFKSpanning T n ε F ↔ ∀ x : X, ∃ y ∈ F, fkDist T n x y ≤ ε := Iff.rfl

/-- $FK$-$(n, \varepsilon)$-separated predicate on $X$: distinct points of $E$ satisfy
$\varepsilon < d_{FK_n}(x, y)$. -/
def IsFKSeparated (T : X → X) (n : ℕ) (ε : ℝ) (E : Set X) : Prop :=
  E.Pairwise fun x y ↦ ε < fkDist T n x y

/-- Definitional unfolding of `IsFKSeparated`. -/
lemma isFKSeparated_def (T : X → X) (n : ℕ) (ε : ℝ) (E : Set X) :
    IsFKSeparated T n ε E = E.Pairwise fun x y ↦ ε < fkDist T n x y := rfl

/-- Characterization of `IsFKSeparated`. -/
@[simp, grind =]
lemma isFKSeparated_iff {T : X → X} {n : ℕ} {ε : ℝ} {E : Set X} :
    IsFKSeparated T n ε E ↔ E.Pairwise fun x y ↦ ε < fkDist T n x y := Iff.rfl

/-- Potential-weighted $FK$-$(n, \varepsilon)$-spanning partition sum
$FKsp_{n,\varepsilon}(X, T, f)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def fkSpanSum (T : X → X) (f : X → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (u : Finset X) (_ : IsFKSpanning T n ε u),
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x))

/-- Definitional unfolding of `fkSpanSum`. -/
lemma fkSpanSum_def (T : X → X) (f : X → ℝ) (n : ℕ) (ε : ℝ) :
    fkSpanSum T f n ε = ⨅ (u : Finset X) (_ : IsFKSpanning T n ε u),
      ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := rfl

/-- Potential-weighted $FK$-$(n, \varepsilon)$-separated partition sum
$FKsr_{n,\varepsilon}(X, T, f)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def fkSepSum (T : X → X) (f : X → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (u : Finset X) (_ : IsFKSeparated T n ε u),
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x))

/-- Definitional unfolding of `fkSepSum`. -/
lemma fkSepSum_def (T : X → X) (f : X → ℝ) (n : ℕ) (ε : ℝ) :
    fkSepSum T f n ε = ⨆ (u : Finset X) (_ : IsFKSeparated T n ε u),
      ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := rfl

/-- Any finite $FK$-$(n, \varepsilon)$-spanning subset bounds `fkSpanSum` from above. -/
lemma fkSpanSum_le_of_isFKSpanning {T : X → X} {f : X → ℝ} {n : ℕ} {ε : ℝ} {u : Finset X}
    (hu : IsFKSpanning T n ε u) :
    fkSpanSum T f n ε ≤ ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) :=
  iInf₂_le (f := fun (v : Finset X) (_ : IsFKSpanning T n ε v) ↦
    ∑ x ∈ v, ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) u hu

/-- Any finite $FK$-$(n, \varepsilon)$-separated subset bounds `fkSepSum` from below. -/
lemma le_fkSepSum_of_isFKSeparated {T : X → X} {f : X → ℝ} {n : ℕ} {ε : ℝ} {u : Finset X}
    (hu : IsFKSeparated T n ε u) :
    ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) ≤ fkSepSum T f n ε :=
  le_iSup₂ (f := fun (v : Finset X) (_ : IsFKSeparated T n ε v) ↦
    ∑ x ∈ v, ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) u hu

/-- Antitonicity of `fkSpanSum` in $\varepsilon$. -/
lemma fkSpanSum_antitone_eps (T : X → X) (f : X → ℝ) (n : ℕ) :
    Antitone fun ε : ℝ ↦ fkSpanSum T f n ε := fun _ _ hε ↦
  biInf_mono fun _ hu x ↦ let ⟨y, hy, hxy⟩ := hu x; ⟨y, hy, hxy.trans hε⟩

/-- Antitonicity of `fkSepSum` in $\varepsilon$. -/
lemma fkSepSum_antitone_eps (T : X → X) (f : X → ℝ) (n : ℕ) :
    Antitone fun ε : ℝ ↦ fkSepSum T f n ε := fun _ _ hε ↦
  biSup_mono fun _ hu _ hx _ hy hne ↦ hε.trans_lt (hu hx hy hne)

/-- Topological pressure with respect to the Feldman–Katok metric:
$PFK(X, T, f) = \lim_{\varepsilon \to 0^+} \limsup_{n \to \infty}
\frac{1}{n} \log FKsp_{n,\varepsilon}(X, T, f)$. -/
noncomputable def pfk (T : X → X) (f : X → ℝ) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε

/-- Definitional unfolding of `pfk`. -/
lemma pfk_def (T : X → X) (f : X → ℝ) :
    pfk T f = ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε := rfl

/-- Convergence of the upper exponential growth rate of `fkSpanSum T f n ε` along `𝓝[>] 0` to
`pfk T f`. -/
theorem tendsto_expGrowthSup_fkSpanSum_eq_pfk (T : X → X) (f : X → ℝ) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (pfk T f)) := by
  have hsSup : (⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε) =
      sSup ((fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε) '' Set.Ioi 0) := by
    simpa only [Set.mem_Ioi] using
      (sSup_image (f := fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSpanSum T f n ε)
        (s := Set.Ioi (0 : ℝ))).symm
  rw [pfk_def, hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ h ↦
    expGrowthSup_monotone fun n ↦ fkSpanSum_antitone_eps T f n h) (OrderTop.bddAbove _)

/-- Birkhoff-sum difference bound between two points admitting an $(n, \eta)$-match of length
$k \ge (1 - \eta) n$. -/
lemma birkhoffSum_sub_le_of_isFKMatch {T : X → X} {f : X → ℝ} {n : ℕ} {η : ℝ} {k : ℕ} {x y : X}
    (hmatch : IsFKMatch T n η k x y) {osc M : ℝ} (hosc_nonneg : 0 ≤ osc)
    (hM : ∀ z : X, |f z| ≤ M) (hosc : ∀ ⦃u v : X⦄, dist u v < η → |f u - f v| ≤ osc)
    (hk : (1 - η) * (n : ℝ) ≤ (k : ℝ)) :
    birkhoffSum T f n x - birkhoffSum T f n y ≤
      (n : ℝ) * (osc + 2 * η * M) := by
  classical
  obtain ⟨i, j, hi, hj, hdist⟩ := hmatch
  have hk_le : k ≤ n := isFKMatch_le ⟨i, j, hi, hj, hdist⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
  let A : Finset (Fin n) := Finset.univ.image i
  let B : Finset (Fin n) := Finset.univ.image j
  have hA_card : (Finset.univ \ A).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hi.injective, Finset.card_fin]
  have hB_card : (Finset.univ \ B).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hj.injective, Finset.card_fin]
  have hsum_x : birkhoffSum T f n x =
      ∑ r ∈ Finset.univ \ A, f (T^[(r : ℕ)] x) + ∑ t : Fin k, f (T^[(i t : ℕ)] x) := by
    change ∑ r ∈ Finset.range n, f (T^[r] x) = _
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_sdiff (Finset.subset_univ A),
      Finset.sum_image (fun a _ b _ hab ↦ hi.injective hab)]
  have hsum_y : birkhoffSum T f n y =
      ∑ s ∈ Finset.univ \ B, f (T^[(s : ℕ)] y) + ∑ t : Fin k, f (T^[(j t : ℕ)] y) := by
    change ∑ s ∈ Finset.range n, f (T^[s] y) = _
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_sdiff (Finset.subset_univ B),
      Finset.sum_image (fun a _ b _ hab ↦ hj.injective hab)]
  have hmatch_sum :
      ∑ t : Fin k, f (T^[(i t : ℕ)] x) - ∑ t : Fin k, f (T^[(j t : ℕ)] y) ≤
        (n : ℝ) * osc := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ t : Fin k, (f (T^[(i t : ℕ)] x) - f (T^[(j t : ℕ)] y))
        ≤ ∑ t : Fin k, |f (T^[(i t : ℕ)] x) - f (T^[(j t : ℕ)] y)| :=
          Finset.sum_le_sum fun t _ ↦ le_abs_self _
      _ ≤ ∑ _t : Fin k, osc := Finset.sum_le_sum fun t _ ↦ hosc (hdist t)
      _ = (k : ℝ) * osc := by simp
      _ ≤ (n : ℝ) * osc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hosc_nonneg
  have hunmatched_x : ∑ r ∈ Finset.univ \ A, f (T^[(r : ℕ)] x) ≤ ((n - k : ℕ) : ℝ) * M := by
    calc ∑ r ∈ Finset.univ \ A, f (T^[(r : ℕ)] x)
        ≤ ∑ r ∈ Finset.univ \ A, |f (T^[(r : ℕ)] x)| :=
          Finset.sum_le_sum fun r _ ↦ le_abs_self _
      _ ≤ ∑ _r ∈ Finset.univ \ A, M := Finset.sum_le_sum fun r _ ↦ hM _
      _ = ((n - k : ℕ) : ℝ) * M := by simp [hA_card]
  have hunmatched_y : - ∑ s ∈ Finset.univ \ B, f (T^[(s : ℕ)] y) ≤ ((n - k : ℕ) : ℝ) * M := by
    calc - ∑ s ∈ Finset.univ \ B, f (T^[(s : ℕ)] y)
        ≤ |∑ s ∈ Finset.univ \ B, f (T^[(s : ℕ)] y)| := neg_le_abs _
      _ ≤ ∑ s ∈ Finset.univ \ B, |f (T^[(s : ℕ)] y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.univ \ B, M := Finset.sum_le_sum fun s _ ↦ hM _
      _ = ((n - k : ℕ) : ℝ) * M := by simp [hB_card]
  have hcast_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
  have hrem_bound : 2 * ((n - k : ℕ) : ℝ) * M ≤ (n : ℝ) * (2 * η * M) := by
    rw [hcast_sub]
    have h1 : (n : ℝ) - (k : ℝ) ≤ η * (n : ℝ) := by linarith
    have h2 : 2 * ((n : ℝ) - (k : ℝ)) ≤ 2 * (η * (n : ℝ)) := by linarith
    calc 2 * ((n : ℝ) - (k : ℝ)) * M ≤ 2 * (η * (n : ℝ)) * M :=
          mul_le_mul_of_nonneg_right h2 hM_nonneg
      _ = (n : ℝ) * (2 * η * M) := by ring
  linarith

private lemma exists_card_le_of_isFKSeparated [CompactSpace X] (T : X → X) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℕ, ∀ u : Finset X, IsFKSeparated T n ε u → u.card ≤ K := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨0, fun u _ ↦ by simp [Finset.eq_empty_of_isEmpty u]⟩
  · obtain ⟨l, _, cell, rep, hcell⟩ := exists_finite_ball_partition (X := X) (half_pos hε)
    refine ⟨l ^ n, fun u hu ↦ ?_⟩
    let sig : X → (Fin n → Fin l) := fun x k ↦ cell (T^[(k : ℕ)] x)
    have hinj : Set.InjOn sig (u : Set X) := fun x hx y hy hxy ↦ by
      by_contra hne
      have hsep : ε < Dynamics.bowenDist T n x y :=
        (hu hx hy hne).trans_le (fkDist_le_bowenDist T n x y)
      cases n with
      | zero => rw [Dynamics.bowenDist_zero] at hsep; linarith
      | succ m =>
        rw [Dynamics.bowenDist_succ, Finset.lt_sup'_iff] at hsep
        obtain ⟨k, _, hk⟩ := hsep
        have heq : cell (T^[(k : ℕ)] x) = cell (T^[(k : ℕ)] y) := congrFun hxy k
        have h1 : dist (T^[(k : ℕ)] x) (rep (cell (T^[(k : ℕ)] x))) < ε / 2 := hcell _
        have h2 : dist (T^[(k : ℕ)] y) (rep (cell (T^[(k : ℕ)] x))) < ε / 2 := by
          rw [heq]; exact hcell _
        have htri := dist_triangle_right (T^[(k : ℕ)] x) (T^[(k : ℕ)] y)
          (rep (cell (T^[(k : ℕ)] x)))
        linarith
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_card_of_injOn sig (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Spanning partition sum is bounded above by separated partition sum on compact spaces:
$FKsp_{n,\varepsilon}(X, T, f) \le FKsr_{n,\varepsilon}(X, T, f)$. -/
theorem fkSpanSum_le_fkSepSum [CompactSpace X] (T : X → X) (f : X → ℝ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    fkSpanSum T f n ε ≤ fkSepSum T f n ε := by
  classical
  obtain ⟨K, hK⟩ := exists_card_le_of_isFKSeparated T n hε
  let S : Set ℕ := {k : ℕ | ∃ u : Finset X, IsFKSeparated T n ε u ∧ u.card = k}
  have hS_ne : S.Nonempty := ⟨0, ∅, by simp, rfl⟩
  have hS_bdd : BddAbove S := ⟨K, fun k ⟨u, hu, heq⟩ ↦ heq ▸ hK u hu⟩
  obtain ⟨u, hu_sep, hu_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hu_span : IsFKSpanning T n ε u := fun x ↦ by
    by_contra! hnot
    have hx_not_mem : x ∉ u := fun hxu ↦ by
      have h0 := hnot x hxu
      rw [fkDist_self] at h0
      linarith
    have h_ins : IsFKSeparated T n ε (↑(insert x u) : Set X) := by
      rw [isFKSeparated_def, Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hu_sep, fun y hy _ ↦ ⟨hnot y hy, by simpa [fkDist_comm] using hnot y hy⟩⟩
    have hle : (insert x u).card ≤ sSup S := le_csSup hS_bdd ⟨insert x u, h_ins, rfl⟩
    rw [Finset.card_insert_of_notMem hx_not_mem, hu_card] at hle
    omega
  exact (fkSpanSum_le_of_isFKSpanning hu_span).trans (le_fkSepSum_of_isFKSeparated hu_sep)

/-- Oscillation-controlled upper bound relating `fkSepSum T f n ε` to
`fkSpanSum T f n (ε / 2)`. -/
theorem fkSepSum_le_exp_mul_fkSpanSum (T : X → X) (f : X → ℝ) (n : ℕ) {ε osc M : ℝ}
    (hε : 0 < ε) (hosc_nonneg : 0 ≤ osc) (hM : ∀ z : X, |f z| ≤ M)
    (hosc : ∀ ⦃u v : X⦄, dist u v < ε → |f u - f v| ≤ osc) :
    fkSepSum T f n ε ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * ε * M))) * fkSpanSum T f n (ε / 2) := by
  classical
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * ε * M)))
  have hK_ne_zero : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hK_ne_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top, fkSpanSum_def]
  refine le_iInf₂ fun G hG ↦ ?_
  rw [ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top]
  refine iSup₂_le fun E hE ↦ ?_
  have hex : ∀ x : X, ∃ y : X, x ∈ E → y ∈ G ∧ fkDist T n x y ≤ ε / 2 := fun x ↦ by
    by_cases hx : x ∈ E
    · obtain ⟨y, hy, hd⟩ := hG x
      exact ⟨y, fun _ ↦ ⟨hy, hd⟩⟩
    · exact ⟨x, fun h ↦ absurd h hx⟩
  choose φ hφ using hex
  have hinj : Set.InjOn φ (E : Set X) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    by_contra hne
    have hsep := hE hx₁ hx₂ hne
    have htri : fkDist T n x₁ x₂ ≤ fkDist T n x₁ (φ x₁) + fkDist T n (φ x₂) x₂ := by
      rw [heq]
      exact fkDist_triangle T n x₁ (φ x₂) x₂
    have hcomm : fkDist T n (φ x₂) x₂ = fkDist T n x₂ (φ x₂) := fkDist_comm T n _ _
    linarith [(hφ x₁ hx₁).2, (hφ x₂ hx₂).2]
  have hpt : ∀ x ∈ E,
      ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) ≤
        K * ENNReal.ofReal (Real.exp (birkhoffSum T f n (φ x))) := fun x hx ↦ by
    dsimp only [K]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hlt : fkDist T n x (φ x) < ε := (hφ x hx).2.trans_lt (half_lt_self hε)
      obtain ⟨k, hk, hmatch⟩ := exists_isFKMatch_of_fkDist_lt (Nat.pos_of_ne_zero hn0) hlt
      have hdiff := birkhoffSum_sub_le_of_isFKMatch hmatch hosc_nonneg hM hosc hk.le
      linarith
  calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T f n x))
      ≤ ∑ x ∈ E, K * ENNReal.ofReal (Real.exp (birkhoffSum T f n (φ x))) :=
        Finset.sum_le_sum hpt
    _ = K * ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T f n (φ x))) := by
        rw [Finset.mul_sum]
    _ = K * ∑ y ∈ E.image φ, ENNReal.ofReal (Real.exp (birkhoffSum T f n y)) := by
        rw [Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab]
    _ ≤ K * ∑ y ∈ G, ENNReal.ofReal (Real.exp (birkhoffSum T f n y)) := by
        gcongr
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (hφ x hx).1

/-- Lemma 3.1: $PFK(X, T, f)$ coincides with the separated-set definition
$\lim_{\varepsilon \to 0^+} \limsup_{n \to \infty}
\frac{1}{n} \log FKsr_{n,\varepsilon}(X, T, f)$. -/
theorem pfk_eq_sep {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (f : C(Y, ℝ)) :
    pfk T f = ⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n : ℕ ↦ fkSepSum T f n ε := by
  rw [pfk_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦ ?_)
  · exact (expGrowthSup_monotone fun n ↦ fkSpanSum_le_fkSepSum T f n hε).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ expGrowthSup fun n : ℕ ↦ fkSepSum T f n r)
        ε hε)
  · obtain ⟨ω, hω_nonneg, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
    obtain ⟨M, hM_nonneg, hM⟩ := Dynamics.exists_abs_le_of_continuous f
    let g : ℝ → ℝ := fun r ↦ ω r + 2 * r * M
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlin : Tendsto (fun r : ℝ ↦ 2 * r * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ ↦ 2 * r * M) := by continuity
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [g] using hω0.add hlin
    refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ₀, hδ₀, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg0 η hη
    let δ : ℝ := min ε (δ₀ / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hδ₀)
    have hδ_le_ε : δ ≤ ε := min_le_left ε (δ₀ / 2)
    have hg_le : g δ ≤ η := by
      have hg_nonneg : 0 ≤ g δ := by
        dsimp [g]
        exact add_nonneg (hω_nonneg δ) (mul_nonneg (mul_nonneg (by norm_num) hδ.le) hM_nonneg)
      have hlt : |δ - 0| < δ₀ := by
        rw [sub_zero, abs_of_pos hδ]
        exact (min_le_right ε (δ₀ / 2)).trans_lt (half_lt_self hδ₀)
      have hdist : dist (g δ) 0 < η := hδ_lt hδ hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hg_nonneg] at hdist
      exact hdist.le
    have hpart : ∀ n : ℕ, fkSepSum T f n ε ≤
        ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2) := fun n ↦ by
      calc fkSepSum T f n ε
          ≤ fkSepSum T f n δ := fkSepSum_antitone_eps T f n hδ_le_ε
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * g δ)) * fkSpanSum T f n (δ / 2) :=
            fkSepSum_le_exp_mul_fkSpanSum T f n hδ (hω_nonneg δ) hM
              (fun _ _ huv ↦ hω_bd huv.le)
        _ ≤ ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) le_rfl
    calc expGrowthSup (fun n : ℕ ↦ fkSepSum T f n ε)
        ≤ expGrowthSup (fun n : ℕ ↦
            ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2)) :=
          expGrowthSup_monotone hpart
      _ ≤ (η : EReal) + expGrowthSup (fun n : ℕ ↦ fkSpanSum T f n (δ / 2)) := by
          have hmul := expGrowthSup_mul_le (u := fun n : ℕ ↦ ENNReal.ofReal (Real.exp (η * n)))
            (v := fun n : ℕ ↦ fkSpanSum T f n (δ / 2))
          rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
          exact hmul (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))
      _ ≤ (⨆ (r : ℝ) (_ : 0 < r), expGrowthSup fun n : ℕ ↦ fkSpanSum T f n r) + (η : EReal) := by
          rw [add_comm]
          exact add_le_add_left (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
            expGrowthSup fun n : ℕ ↦ fkSpanSum T f n r) (δ / 2) (half_pos hδ)) _

/-- Convergence of the upper exponential growth rate of `fkSepSum T f n ε` along `𝓝[>] 0` to
`pfk T f`. -/
theorem tendsto_expGrowthSup_fkSepSum_eq_pfk {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (f : C(Y, ℝ)) :
    Tendsto (fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSepSum T f n ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (pfk T f)) := by
  have hsSup : (⨆ (ε : ℝ) (_ : 0 < ε), expGrowthSup fun n : ℕ ↦ fkSepSum T f n ε) =
      sSup ((fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSepSum T f n ε) '' Set.Ioi 0) := by
    simpa only [Set.mem_Ioi] using
      (sSup_image (f := fun ε : ℝ ↦ expGrowthSup fun n : ℕ ↦ fkSepSum T f n ε)
        (s := Set.Ioi (0 : ℝ))).symm
  rw [pfk_eq_sep T f, hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ h ↦
    expGrowthSup_monotone fun n ↦ fkSepSum_antitone_eps T f n h) (OrderTop.bddAbove _)

end FKPressureAndLemma31

section EquivalenceTheorem32

private lemma strictMono_eq_of_image_eq {k n : ℕ} {i₁ i₂ : Fin k → Fin n}
    (hi₁ : StrictMono i₁) (hi₂ : StrictMono i₂)
    (him : Finset.univ.image i₁ = Finset.univ.image i₂) : i₁ = i₂ := by
  funext a
  generalize hm : a.1 = m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    subst hm
    have hmem₁ : i₁ a ∈ Finset.univ.image i₂ :=
      him ▸ Finset.mem_image_of_mem i₁ (Finset.mem_univ a)
    rcases Finset.mem_image.mp hmem₁ with ⟨b, _, hbi₂⟩
    have hmem₂ : i₂ a ∈ Finset.univ.image i₁ :=
      him.symm ▸ Finset.mem_image_of_mem i₂ (Finset.mem_univ a)
    rcases Finset.mem_image.mp hmem₂ with ⟨c, _, hci₁⟩
    rcases lt_trichotomy b a with hba | rfl | hab
    · have heq := ih b.1 hba b rfl
      rw [← heq] at hbi₂
      exact absurd hbi₂ (hi₁ hba).ne
    · exact hbi₂.symm
    · have hlt : i₁ c < i₁ a := by
        rw [hci₁, ← hbi₂]
        exact hi₂ hab
      have hca : c < a := by
        by_contra hle
        exact not_lt_of_ge (hi₁.monotone (not_lt.mp hle)) hlt
      have heq := ih c.1 hca c rfl
      rw [heq] at hci₁
      exact absurd hci₁ (hi₂ hca).ne

private lemma card_strictMono_fin_le (k n : ℕ) :
    Fintype.card {i : Fin k → Fin n // StrictMono i} ≤ Nat.choose n k := by
  classical
  let φ : {i : Fin k → Fin n // StrictMono i} →
      (Finset.univ : Finset (Fin n)).powersetCard k :=
    fun i ↦ ⟨Finset.univ.image i.1, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ i.2.injective, Finset.card_fin]⟩⟩
  have hinj : Function.Injective φ := fun i₁ i₂ h ↦ by
    have him : Finset.univ.image i₁.1 = Finset.univ.image i₂.1 := congrArg Subtype.val h
    exact Subtype.ext (strictMono_eq_of_image_eq i₁.2 i₂.2 him)
  calc Fintype.card {i : Fin k → Fin n // StrictMono i}
      ≤ Fintype.card ((Finset.univ : Finset (Fin n)).powersetCard k) :=
        Fintype.card_le_of_injective φ hinj
    _ = Nat.choose n k := by simp

private lemma choose_le_choose_of_le_half {n d m : ℕ} (hdm : d ≤ m) (hm : 2 * m ≤ n) :
    Nat.choose n d ≤ Nat.choose n m := by
  induction m with
  | zero =>
    have hd : d = 0 := Nat.eq_zero_of_le_zero hdm
    subst hd
    exact le_rfl
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans ?_
      have hrec := Nat.choose_succ_right_eq n r
      have hle : r + 1 ≤ n - r := by omega
      have hmul : (r + 1) * Nat.choose n (r + 1) ≤ (n - r) * Nat.choose n (r + 1) :=
        Nat.mul_le_mul_right _ hle
      nlinarith

private structure CylinderIdx (n l m : ℕ) where
  r : Fin (m + 1)
  i : {f : Fin (n - r.1) → Fin n // StrictMono f}
  j : {f : Fin (n - r.1) → Fin n // StrictMono f}
  t : {s : Fin n // s ∉ Set.range j.1} → Fin l

private noncomputable instance instFintypeCylinderIdx (n l m : ℕ) :
    Fintype (CylinderIdx n l m) := by
  classical
  exact Fintype.ofEquiv
    (Σ r : Fin (m + 1),
      {f : Fin (n - r.1) → Fin n // StrictMono f} ×
      Σ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
        ({s : Fin n // s ∉ Set.range j.1} → Fin l))
    { toFun := fun ⟨r, i, j, t⟩ ↦ ⟨r, i, j, t⟩
      invFun := fun ⟨r, i, j, t⟩ ↦ ⟨r, i, j, t⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_cylinderIdx_le {n l m : ℕ} (hl : 1 ≤ l) (hm : 2 * m ≤ n) :
    Fintype.card (CylinderIdx n l m) ≤ (m + 1) * (Nat.choose n m ^ 2 * l ^ m) := by
  classical
  have hfib : ∀ r : Fin (m + 1),
      Fintype.card ({f : Fin (n - r.1) → Fin n // StrictMono f} ×
        Σ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
          ({s : Fin n // s ∉ Set.range j.1} → Fin l)) ≤
        Nat.choose n m ^ 2 * l ^ m := fun r ↦ by
    have hr_le_n : r.1 ≤ n := by omega
    have hchoose : Nat.choose n (n - r.1) ≤ Nat.choose n m := by
      rw [Nat.choose_symm hr_le_n]
      exact choose_le_choose_of_le_half (Nat.lt_succ_iff.mp r.2) hm
    have hunmatched : ∀ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
        Fintype.card {s : Fin n // s ∉ Set.range j.1} = r.1 := fun j ↦ by
      have hcard : (Finset.univ.filter fun s : Fin n ↦ s ∉ Set.range j.1).card = r.1 := by
        have hcomp : (Finset.univ.filter fun s : Fin n ↦ s ∉ Set.range j.1) =
            Finset.univ \ Finset.univ.image j.1 := by
          ext s
          simp
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_image_of_injective _ j.2.injective, Finset.card_fin]
        omega
      simpa [Fintype.card_subtype] using hcard
    rw [Fintype.card_prod, Fintype.card_sigma]
    have hsum_j :
        (∑ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
          Fintype.card ({s : Fin n // s ∉ Set.range j.1} → Fin l)) ≤
          Nat.choose n m * l ^ m := by
      calc ∑ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
            Fintype.card ({s : Fin n // s ∉ Set.range j.1} → Fin l)
          = ∑ _j : {f : Fin (n - r.1) → Fin n // StrictMono f}, l ^ r.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Fintype.card_fun, Fintype.card_fin, hunmatched j]
        _ = Fintype.card {f : Fin (n - r.1) → Fin n // StrictMono f} * l ^ r.1 := by simp
        _ ≤ Nat.choose n m * l ^ m :=
            Nat.mul_le_mul ((card_strictMono_fin_le (n - r.1) n).trans hchoose)
              (Nat.pow_le_pow_right hl (Nat.lt_succ_iff.mp r.2))
    calc Fintype.card {f : Fin (n - r.1) → Fin n // StrictMono f} *
          ∑ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
            Fintype.card ({s : Fin n // s ∉ Set.range j.1} → Fin l)
        ≤ Nat.choose n m * (Nat.choose n m * l ^ m) :=
          Nat.mul_le_mul ((card_strictMono_fin_le (n - r.1) n).trans hchoose) hsum_j
      _ = Nat.choose n m ^ 2 * l ^ m := by ring
  let e := Fintype.equivFin (CylinderIdx n l m)
  have hcard_eq : Fintype.card (CylinderIdx n l m) =
      ∑ r : Fin (m + 1),
        Fintype.card ({f : Fin (n - r.1) → Fin n // StrictMono f} ×
          Σ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
            ({s : Fin n // s ∉ Set.range j.1} → Fin l)) := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun c ↦ ⟨c.r, c.i, c.j, c.t⟩
        invFun := fun ⟨r, i, j, t⟩ ↦ ⟨r, i, j, t⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard_eq]
  calc ∑ r : Fin (m + 1),
        Fintype.card ({f : Fin (n - r.1) → Fin n // StrictMono f} ×
          Σ j : {f : Fin (n - r.1) → Fin n // StrictMono f},
            ({s : Fin n // s ∉ Set.range j.1} → Fin l))
      ≤ ∑ _r : Fin (m + 1), (Nat.choose n m ^ 2 * l ^ m) :=
        Finset.sum_le_sum fun r _ ↦ hfib r
    _ = (m + 1) * (Nat.choose n m ^ 2 * l ^ m) := by simp

private lemma tendsto_log_two_mul_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / ((1 / 2 : ℝ) * x + 0)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 / 2 : ℝ) 0 1 (by norm_num)
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hcomp : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / ((1 / 2 : ℝ) * (2 * (n : ℝ)) + 0))
      atTop (𝓝 0) := h1.comp h2
  have heq : (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / ((1 / 2 : ℝ) * (2 * (n : ℝ)) + 0)) =
      fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (n : ℝ) := funext fun n ↦ by
    congr 1
    ring
  rwa [heq] at hcomp

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ≥0∞) :
    ∑ y ∈ s.biUnion t, g y ≤ ∑ x ∈ s, ∑ y ∈ t x, g y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ y ∈ t a ∪ s.biUnion t, g y
        ≤ ∑ y ∈ t a ∪ s.biUnion t, g y + ∑ y ∈ t a ∩ s.biUnion t, g y := le_self_add
      _ = ∑ y ∈ t a, g y + ∑ y ∈ s.biUnion t, g y := Finset.sum_union_inter
      _ ≤ ∑ y ∈ t a, g y + ∑ x ∈ s, ∑ y ∈ t x, g y := add_le_add_right ih _

/-- Scale-level comparison
`fkSpanSum T f n ε ≤ Dynamics.metricBowenSpanSum T f Set.univ 1 ε n`. -/
lemma fkSpanSum_le_metricBowenSpanSum {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (n : ℕ) (ε : ℝ) :
    fkSpanSum T f n ε ≤ Dynamics.metricBowenSpanSum T f Set.univ 1 ε n := by
  rw [Dynamics.metricBowenSpanSum_def]
  refine le_iInf₂ fun u hu ↦ ?_
  have hsp : IsFKSpanning T n ε u := fun x ↦ by
    obtain ⟨y, hyu, hxy⟩ := hu x (Set.mem_univ x)
    exact ⟨y, hyu, (fkDist_le_bowenDist T n x y).trans hxy⟩
  calc fkSpanSum T f n ε
      ≤ ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) :=
        fkSpanSum_le_of_isFKSpanning hsp
    _ = ∑ x ∈ u, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n x)) := by
        simp only [one_mul]

/-- Remark 3.3: Because $d_{FK_n}(x, y) \le d_n(x, y)$, the Feldman–Katok topological pressure
approximates classical topological pressure from below: $PFK(X, T, f) \le P(X, T, f)$. -/
theorem pfk_le_topologicalPressure {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (f : C(X, ℝ)) :
    pfk T f ≤ Dynamics.topologicalPressure T f Set.univ := by
  rw [pfk_def, Dynamics.topologicalPressure_eq_iSup_metricBowenSpanSum T f]
  refine iSup₂_le fun ε hε ↦ ?_
  exact (expGrowthSup_monotone fun n ↦ fkSpanSum_le_metricBowenSpanSum T f n ε).trans
    (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
      expGrowthSup (Dynamics.metricBowenSpanSum T f Set.univ 1 r)) ε hε)

private lemma metricBowenSpanSum_le_cyl_mul_fkSpanSum {X : Type*} [MetricSpace X]
    [Nonempty X] (T : X → X) (f : C(X, ℝ)) {l : ℕ} (hl : 0 < l)
    (cell : X → Fin l) (rep : Fin l → X) {ε : ℝ} (hε : 0 < ε)
    (hcell : ∀ z : X, dist z (rep (cell z)) < ε / 2)
    {δ osc M : ℝ} (hδ0 : 0 < δ) (hδ_eps : 2 * δ ≤ ε) (hδ_half : δ < 1 / 2)
    (hosc_nonneg : 0 ≤ osc) (hM : ∀ z : X, |f z| ≤ M)
    (hosc : ∀ ⦃u v : X⦄, dist u v < δ → |f u - f v| ≤ osc) (n : ℕ) :
    Dynamics.metricBowenSpanSum T f Set.univ 1 ε n ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
        (((Nat.floor (δ * (n : ℝ)) + 1 : ℕ) : ℝ≥0∞) *
          ((Nat.choose n (Nat.floor (δ * (n : ℝ))) ^ 2 * l ^ Nat.floor (δ * (n : ℝ)) : ℕ) :
            ℝ≥0∞)) *
        fkSpanSum T f n (δ / 2) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [Dynamics.metricBowenSpanSum_def, fkSpanSum_def]
    have hsp0 : Dynamics.IsClosedBowenSpanning T Set.univ 0 ε ({x₀} : Finset X) := fun z _ ↦
      ⟨x₀, Finset.mem_singleton_self x₀, by rw [Dynamics.bowenDist_zero]; exact hε.le⟩
    have hleft : (⨅ (u : Finset X) (_ : Dynamics.IsClosedBowenSpanning T Set.univ 0 ε u),
        ∑ x ∈ u, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f 0 x))) ≤ 1 := by
      exact (iInf₂_le ({x₀} : Finset X) hsp0).trans_eq (by simp)
    have hright : (1 : ℝ≥0∞) ≤
        ⨅ (u : Finset X) (_ : IsFKSpanning T 0 (δ / 2) u),
          ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f 0 x)) := by
      refine le_iInf₂ fun u hu ↦ ?_
      obtain ⟨y, hyu, _⟩ := hu x₀
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (birkhoffSum T f 0 y)) := by simp
        _ ≤ ∑ x ∈ u, ENNReal.ofReal (Real.exp (birkhoffSum T f 0 x)) :=
          Finset.single_le_sum
            (f := fun z : X ↦ ENNReal.ofReal (Real.exp (birkhoffSum T f 0 z)))
            (fun _ _ ↦ bot_le) hyu
    have hcoef1 : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (((0 : ℕ) : ℝ) * (osc + 2 * δ * M))) *
          (((Nat.floor (δ * ((0 : ℕ) : ℝ)) + 1 : ℕ) : ℝ≥0∞) *
            ((Nat.choose 0 (Nat.floor (δ * ((0 : ℕ) : ℝ))) ^ 2 *
              l ^ Nat.floor (δ * ((0 : ℕ) : ℝ)) : ℕ) : ℝ≥0∞)) := by
      simp
    calc (⨅ (u : Finset X) (_ : Dynamics.IsClosedBowenSpanning T Set.univ 0 ε u),
          ∑ x ∈ u, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f 0 x)))
        ≤ 1 := hleft
      _ = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul' hcoef1 hright
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let m : ℕ := Nat.floor (δ * (n : ℝ))
    have hm_le_real : (m : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
    have hm_half : 2 * m ≤ n := by
      have h1 : (2 * m : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h1
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
        (((m + 1 : ℕ) : ℝ≥0∞) * ((Nat.choose n m ^ 2 * l ^ m : ℕ) : ℝ≥0∞))
    have hC_ne_zero : C ≠ 0 := by
      refine mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ?_
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) ?_
      exact Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Nat.choose_pos (by omega)).ne')
        (pow_ne_zero m hl.ne'))
    have hC_ne_top : C ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    rw [← ENNReal.inv_mul_le_iff hC_ne_zero hC_ne_top, fkSpanSum_def]
    refine le_iInf₂ fun F hF ↦ ?_
    rw [ENNReal.inv_mul_le_iff hC_ne_zero hC_ne_top]
    let cyl : X → CylinderIdx n l m → Set X := fun x idx ↦
      {y : X |
        (∀ h : Fin (n - idx.r.1),
          dist (T^[(idx.j.1 h : ℕ)] y) (T^[(idx.i.1 h : ℕ)] x) < δ) ∧
        ∀ (s : Fin n) (hs : s ∉ Set.range idx.j.1), cell (T^[(s : ℕ)] y) = idx.t ⟨s, hs⟩}
    have hpick_ex : ∀ (x : X) (idx : CylinderIdx n l m),
        ∃ y : X, (cyl x idx).Nonempty → y ∈ cyl x idx := fun x idx ↦ by
      by_cases hne : (cyl x idx).Nonempty
      · exact ⟨hne.choose, fun _ ↦ hne.choose_spec⟩
      · obtain ⟨x₀⟩ := ‹Nonempty X›
        exact ⟨x₀, fun h ↦ absurd h hne⟩
    choose pick hpick using hpick_ex
    let Fx : X → Finset X := fun x ↦
      (Finset.univ.filter fun idx : CylinderIdx n l m ↦ (cyl x idx).Nonempty).image (pick x)
    let F' : Finset X := F.biUnion Fx
    have hF'_span : Dynamics.IsClosedBowenSpanning T Set.univ n ε F' := by
      intro z _
      obtain ⟨x, hxF, hzx⟩ := hF z
      have hxz : fkDist T n x z ≤ δ / 2 := (fkDist_comm T n x z).trans_le hzx
      have hxz_lt : fkDist T n x z < δ := hxz.trans_lt (by linarith)
      obtain ⟨k, hk, i, j, hi, hj, hdist⟩ := exists_isFKMatch_of_fkDist_lt hn_pos hxz_lt
      have hk_le : k ≤ n := isFKMatch_le ⟨i, j, hi, hj, hdist⟩
      have hd_le_m : n - k ≤ m := by
        refine Nat.le_floor ?_
        rw [Nat.cast_sub hk_le]
        linarith
      let r : Fin (m + 1) := ⟨n - k, Nat.lt_succ_of_le hd_le_m⟩
      have hr_eq : n - r.1 = k := by dsimp [r]; omega
      let i' : {f : Fin (n - r.1) → Fin n // StrictMono f} :=
        ⟨fun h ↦ i (Fin.cast hr_eq h), fun a b hab ↦ hi (Fin.lt_def.mpr hab)⟩
      let j' : {f : Fin (n - r.1) → Fin n // StrictMono f} :=
        ⟨fun h ↦ j (Fin.cast hr_eq h), fun a b hab ↦ hj (Fin.lt_def.mpr hab)⟩
      let t' : {s : Fin n // s ∉ Set.range j'.1} → Fin l := fun s ↦ cell (T^[(s.1 : ℕ)] z)
      let idx : CylinderIdx n l m := ⟨r, i', j', t'⟩
      have hz_mem : z ∈ cyl x idx := ⟨fun h ↦ by
        rw [dist_comm]
        exact hdist (Fin.cast hr_eq h), fun _ _ ↦ rfl⟩
      have hy_mem : pick x idx ∈ cyl x idx := hpick x idx ⟨z, hz_mem⟩
      have hy_in_F' : pick x idx ∈ F' :=
        Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_image.mpr
          ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ⟨z, hz_mem⟩⟩, rfl⟩⟩
      refine ⟨pick x idx, hy_in_F', ?_⟩
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [Dynamics.bowenDist_succ, Finset.sup'_le_iff]
      intro s _
      by_cases hs : s ∈ Set.range j'.1
      · rcases hs with ⟨h, rfl⟩
        have h1 : dist (T^[(j'.1 h : ℕ)] (pick x idx)) (T^[(i'.1 h : ℕ)] x) < δ := hy_mem.1 h
        have h2 : dist (T^[(j'.1 h : ℕ)] z) (T^[(i'.1 h : ℕ)] x) < δ := hz_mem.1 h
        have htri := dist_triangle_right (T^[(j'.1 h : ℕ)] (pick x idx))
          (T^[(j'.1 h : ℕ)] z) (T^[(i'.1 h : ℕ)] x)
        rw [dist_comm] at htri
        linarith
      · have hcell_eq : cell (T^[(s : ℕ)] (pick x idx)) = cell (T^[(s : ℕ)] z) := hy_mem.2 s hs
        have h1 :
            dist (T^[(s : ℕ)] (pick x idx)) (rep (cell (T^[(s : ℕ)] (pick x idx)))) < ε / 2 :=
          hcell _
        have h2 : dist (T^[(s : ℕ)] z) (rep (cell (T^[(s : ℕ)] (pick x idx)))) < ε / 2 := by
          rw [hcell_eq]; exact hcell _
        have htri := dist_triangle_right (T^[(s : ℕ)] (pick x idx)) (T^[(s : ℕ)] z)
          (rep (cell (T^[(s : ℕ)] (pick x idx))))
        rw [dist_comm] at htri
        linarith
    have hFx_sum : ∀ x ∈ F,
        ∑ y ∈ Fx x, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n y)) ≤
          C * ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := fun x _ ↦ by
      have hterm : ∀ y ∈ Fx x,
          ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n y)) ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
              ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨idx, hidx_f, rfl⟩
        have hy_mem : pick x idx ∈ cyl x idx := hpick x idx (Finset.mem_filter.mp hidx_f).2
        have hmatch : IsFKMatch T n δ (n - idx.r.1) (pick x idx) x :=
          ⟨idx.j.1, idx.i.1, idx.j.2, idx.i.2, hy_mem.1⟩
        have hk_ge : (1 - δ) * (n : ℝ) ≤ ((n - idx.r.1 : ℕ) : ℝ) := by
          have hr_le : idx.r.1 ≤ n := by omega
          rw [Nat.cast_sub hr_le]
          have hr_m : (idx.r.1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp idx.r.2)
          nlinarith
        have hdiff := birkhoffSum_sub_le_of_isFKMatch hmatch hosc_nonneg hM hosc hk_ge
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        linarith
      have hcard_Fx : (Fx x).card ≤ (m + 1) * (Nat.choose n m ^ 2 * l ^ m) :=
        (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
          (by simpa using card_cylinderIdx_le (Nat.succ_le_of_lt hl) hm_half)
      calc ∑ y ∈ Fx x, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n y))
          ≤ ∑ _y ∈ Fx x, (ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
              ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) :=
            Finset.sum_le_sum hterm
        _ = ((Fx x).card : ℝ≥0∞) *
              (ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
                ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) := by simp
        _ ≤ (((m + 1) * (Nat.choose n m ^ 2 * l ^ m) : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal (Real.exp ((n : ℝ) * (osc + 2 * δ * M))) *
                ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) := by
            gcongr
        _ = C * ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := by
            dsimp only [C]
            rw [Nat.cast_mul]
            ring
    calc Dynamics.metricBowenSpanSum T f Set.univ 1 ε n
        ≤ ∑ y ∈ F', ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n y)) :=
          Dynamics.metricBowenSpanSum_le_of_isClosedBowenSpanning hF'_span
      _ ≤ ∑ x ∈ F, ∑ y ∈ Fx x, ENNReal.ofReal (Real.exp (1 * birkhoffSum T f n y)) :=
          sum_biUnion_le_of_nonneg F Fx _
      _ ≤ ∑ x ∈ F, (C * ENNReal.ofReal (Real.exp (birkhoffSum T f n x))) :=
          Finset.sum_le_sum hFx_sum
      _ = C * ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum T f n x)) := by
          rw [Finset.mul_sum]

/-- Upper bound of Theorem 3.2: $P(X, T, f) \le PFK(X, T, f)$. -/
theorem topologicalPressure_le_pfk {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X → X) (f : C(X, ℝ)) :
    Dynamics.topologicalPressure T f Set.univ ≤ pfk T f := by
  rw [Dynamics.topologicalPressure_eq_iSup_metricBowenSpanSum T f]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨l, hl, cell, rep, hcell⟩ := exists_finite_ball_partition (X := X) (half_pos hε)
  obtain ⟨ω, hω_nonneg, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
  obtain ⟨M, hM_nonneg, hM⟩ := Dynamics.exists_abs_le_of_continuous f
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let ent : ℝ → ℝ := fun δ ↦ Real.log (1 + Real.sqrt δ) - (δ / 2) * Real.log δ
  let err : ℝ → ℝ := fun δ ↦ ω δ + 2 * δ * M + δ * Real.log (l : ℝ) + 2 * ent δ
  have herr0 : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlin1 : Tendsto (fun δ : ℝ ↦ 2 * δ * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ 2 * δ * M) := by continuity
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlin2 : Tendsto (fun δ : ℝ ↦ δ * Real.log (l : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ δ * Real.log (l : ℝ)) := by continuity
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hent2 : Tendsto (fun δ : ℝ ↦ 2 * ent δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_choose_entropy_bound.const_mul 2
    simpa [err] using ((hω0.add hlin1).add hlin2).add hent2
  refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ₀, hδ₀, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp herr0 (η / 2) (half_pos hη)
  let δ : ℝ := min (min (ε / 2) (1 / 4)) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hε) (by norm_num)) (half_pos hδ₀)
  have hδ_eps : 2 * δ ≤ ε := by
    have h1 : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_quarter : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_half : δ < 1 / 2 := hδ_quarter.trans_lt (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have herr_le : err δ ≤ η / 2 := by
    have hdist : dist (err δ) 0 < η / 2 := by
      refine hδ_lt hδ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact hδ_lt_δ₀
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  have hbinom_base_pos : 0 < (1 + Real.sqrt δ) / (Real.sqrt δ) ^ δ :=
    div_pos (by positivity) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδ) δ)
  have hlog_binom : Real.log ((1 + Real.sqrt δ) / (Real.sqrt δ) ^ δ) = ent δ := by
    rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδ) δ).ne',
      Real.log_rpow (Real.sqrt_pos.mpr hδ), Real.log_sqrt hδ.le]
    dsimp [ent]
    ring
  have hcoef_bound : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((n : ℝ) * (ω δ + 2 * δ * M))) *
        (((Nat.floor (δ * (n : ℝ)) + 1 : ℕ) : ℝ≥0∞) *
          ((Nat.choose n (Nat.floor (δ * (n : ℝ))) ^ 2 * l ^ Nat.floor (δ * (n : ℝ)) : ℕ) :
            ℝ≥0∞)) ≤
        ENNReal.ofReal (Real.exp (η * (n : ℝ))) := by
    have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log (2 * (n : ℝ)) / (n : ℝ) < η / 2 :=
      tendsto_log_two_mul_div_nat.eventually (gt_mem_nhds (half_pos hη))
    refine (hlog_ev.and (eventually_gt_atTop 0)).mono fun n ⟨hlog_n, hn_pos⟩ ↦ ?_
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let m : ℕ := Nat.floor (δ * (n : ℝ))
    have hm_le : (m : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
    have hm_succ_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      push_cast
      nlinarith
    have hch_le : (Nat.choose n m : ℝ) ≤ ((1 + Real.sqrt δ) / (Real.sqrt δ) ^ δ) ^ (n : ℝ) :=
      choose_le_geom_pow hδ (hδ_half.trans (by norm_num)) hm_le
    have hpow_le : (l : ℝ) ^ m ≤ Real.exp ((n : ℝ) * (δ * Real.log (l : ℝ))) := by
      calc (l : ℝ) ^ m = (l : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
        _ ≤ (l : ℝ) ^ (δ * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) hm_le
        _ = Real.exp (Real.log (l : ℝ) * (δ * (n : ℝ))) := Real.rpow_def_of_pos hl_pos _
        _ = Real.exp ((n : ℝ) * (δ * Real.log (l : ℝ))) := by ring_nf
    have hch2_le : (Nat.choose n m : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) * (2 * ent δ)) := by
      calc (Nat.choose n m : ℝ) ^ 2
          ≤ (((1 + Real.sqrt δ) / (Real.sqrt δ) ^ δ) ^ (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hch_le 2
        _ = (Real.exp (ent δ * (n : ℝ))) ^ 2 := by
            rw [Real.rpow_def_of_pos hbinom_base_pos, hlog_binom]
        _ = Real.exp ((n : ℝ) * (2 * ent δ)) := by
            rw [← Real.exp_nat_mul]
            push_cast
            ring_nf
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * (η / 2)) := by
      rw [div_lt_iff₀ hn_real_pos] at hlog_n
      have hlog_lt : Real.log (2 * (n : ℝ)) < (n : ℝ) * (η / 2) := by linarith
      calc ((m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := hm_succ_le
        _ = Real.exp (Real.log (2 * (n : ℝ))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((n : ℝ) * (η / 2)) := Real.exp_le_exp.mpr hlog_lt.le
    change ENNReal.ofReal (Real.exp ((n : ℝ) * (ω δ + 2 * δ * M))) *
        (((m + 1 : ℕ) : ℝ≥0∞) * ((Nat.choose n m ^ 2 * l ^ m : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp (η * (n : ℝ)))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc Real.exp ((n : ℝ) * (ω δ + 2 * δ * M)) *
          (((m : ℝ) + 1) * ((Nat.choose n m : ℝ) ^ 2 * (l : ℝ) ^ m))
        ≤ Real.exp ((n : ℝ) * (ω δ + 2 * δ * M)) *
            (Real.exp ((n : ℝ) * (η / 2)) *
              (Real.exp ((n : ℝ) * (2 * ent δ)) *
                Real.exp ((n : ℝ) * (δ * Real.log (l : ℝ))))) := by
          have hm1_le' : (m : ℝ) + 1 ≤ Real.exp ((n : ℝ) * (η / 2)) := by simpa using hm1_le
          gcongr
      _ = Real.exp ((n : ℝ) * (err δ + η / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          dsimp [err]
          ring_nf
      _ ≤ Real.exp (η * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  have hev_full : ∀ᶠ n : ℕ in atTop,
      Dynamics.metricBowenSpanSum T f Set.univ 1 ε n ≤
        ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2) := by
    refine hcoef_bound.mono fun n hn_coef ↦ ?_
    calc Dynamics.metricBowenSpanSum T f Set.univ 1 ε n
        ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (ω δ + 2 * δ * M))) *
            (((Nat.floor (δ * (n : ℝ)) + 1 : ℕ) : ℝ≥0∞) *
              ((Nat.choose n (Nat.floor (δ * (n : ℝ))) ^ 2 *
                l ^ Nat.floor (δ * (n : ℝ)) : ℕ) : ℝ≥0∞)) *
            fkSpanSum T f n (δ / 2) :=
          metricBowenSpanSum_le_cyl_mul_fkSpanSum T f hl cell rep hε hcell hδ hδ_eps hδ_half
            (hω_nonneg δ) hM (fun _ _ huv ↦ hω_bd huv.le) n
      _ ≤ ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2) := by
          gcongr
  calc expGrowthSup (Dynamics.metricBowenSpanSum T f Set.univ 1 ε)
      ≤ expGrowthSup (fun n : ℕ ↦
          ENNReal.ofReal (Real.exp (η * (n : ℝ))) * fkSpanSum T f n (δ / 2)) :=
        ExpGrowth.expGrowthSup_le_of_eventually_le (b := 1) ENNReal.one_ne_top
          (by simpa using hev_full)
    _ ≤ (η : EReal) + expGrowthSup (fun n : ℕ ↦ fkSpanSum T f n (δ / 2)) := by
        have hmul := expGrowthSup_mul_le (u := fun n : ℕ ↦ ENNReal.ofReal (Real.exp (η * n)))
          (v := fun n : ℕ ↦ fkSpanSum T f n (δ / 2))
        rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
        exact hmul (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))
    _ ≤ pfk T f + (η : EReal) := by
        rw [add_comm, pfk_def]
        exact add_le_add_left (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
          expGrowthSup fun n : ℕ ↦ fkSpanSum T f n r) (δ / 2) (half_pos hδ)) _

/-- Theorem 3.2: For a topological dynamical system $(X, T)$ and a continuous potential
$f \in C(X, \mathbb{R})$, the Feldman–Katok topological pressure coincides with the classical
topological pressure: $PFK(X, T, f) = P(X, T, f)$. -/
theorem pfk_eq_topologicalPressure {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {T : X → X} (_hT : Continuous T) (f : C(X, ℝ)) :
    pfk T f = Dynamics.topologicalPressure T f Set.univ :=
  le_antisymm (pfk_le_topologicalPressure T f) (topologicalPressure_le_pfk T f)

end EquivalenceTheorem32

end Papers.arxiv_2305_04057
