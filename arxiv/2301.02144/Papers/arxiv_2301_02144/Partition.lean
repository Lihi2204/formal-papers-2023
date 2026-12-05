module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v1), https://arxiv.org/abs/2301.02144v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_02144.GeneralizedBoolean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable Partitions and Path-Restricted Generalised Boolean Functions

This module formalizes the variable partition $(J, J_s, I)$, path permutation $\pi$, end vertices
$(\gamma_1, \gamma_2)$, and the path-restricted generalised Boolean function class
`IsRestrictedPathGBF` from Section II-D (Lemma 2, Equation (5)) and Example 1 of Nishant Kumar,
Sudhan Majhi, and Ashish K. Upadhyay, *"A Direct and New Construction of Near-Optimal Multiple ZCZ
Sequence Sets"* (`arXiv:2301.02144v1`). It also proves the intrinsic graph-theoretic
characterization of `IsRestrictedPathGBF` via `restrictedGBFGraph`: deleting $J$ yields $s$
isolated vertices in $J_s$ together with a path on $I$ having end vertices $\gamma_1, \gamma_2$.

## Main declarations

* `Papers.arxiv_2301_02144.PathVariablePartition`: variable partition of $\{0, \dots, m - 1\}$
  into $J = \{j_0, \dots, j_{k-1-s}\} \subset \{0, \dots, m - s - 1\}$,
  $J_s = \{j_{k-s}, \dots, j_{k-1}\} = \{m - s, \dots, m - 1\}$ (as a set, without fixing an
  artificial ordering on $J_s$), and $I = \{0, \dots, m - s - 1\} \setminus J$, with path
  permutation $\pi$ and end vertices $\gamma_1, \gamma_2$.
* `Papers.arxiv_2301_02144.PathVariablePartition.restrictJ`,
  `Papers.arxiv_2301_02144.PathVariablePartition.restrictJs`,
  `Papers.arxiv_2301_02144.PathVariablePartition.exists_restrictJs_eq_of_le`,
  `Papers.arxiv_2301_02144.PathVariablePartition.activePathPerm`: variable embeddings and
  oriented path permutation.
* `Papers.arxiv_2301_02144.canonicalPathVariablePartition`,
  `Papers.arxiv_2301_02144.example1Partition`: canonical partition for all
  $0 \le s \le k \le m - 2$ and the concrete $m = 4, k = 2, s = 1$ Example 1 partition.
* `Papers.arxiv_2301_02144.pathQuadraticTerm`,
  `Papers.arxiv_2301_02144.IsRestrictedPathGBF`: the path quadratic form
  $(q / 2) \sum_{\beta=0}^{m-k-2} x_{i_{\pi(\beta)}} x_{i_{\pi(\beta+1)}}$ and the
  path-plus-affine restriction condition of Equation (5).
* `Papers.arxiv_2301_02144.restrictedGBFGraph_adj_iff_of_isRestrictedPathGBF`,
  `Papers.arxiv_2301_02144.restrictedGBFGraph_isolated_restrictJs`: intrinsic graph
  characterization proving that for any `IsRestrictedPathGBF P f` and even $q \ge 2$, the
  restricted graph $G(f|_{\mathbf{x}_J = \mathbf{e}})$ consists of $s$ isolated vertices in $J_s$
  and a single path on $I$ along $\pi$ with end vertices $\gamma_1, \gamma_2$.
* `Papers.arxiv_2301_02144.example1F`,
  `Papers.arxiv_2301_02144.isRestrictedPathGBF_example1F`: the Example 1 Boolean function
  $f(x_0, x_1, x_2, x_3) = x_0 x_1 + x_0 x_2 + x_0 x_3 + x_1 x_2 + x_1 + x_2$.

## Source correspondence

* Section II-D, Lemma 2 `\label{l2}`, variable partition (`lines 213–216, 225`):
  `PathVariablePartition`, `PathVariablePartition.restrictJ`, `PathVariablePartition.restrictJs`,
  `PathVariablePartition.activePathPerm`, `canonicalPathVariablePartition`.
* Section II-B and II-D, Lemma 2, Equation (5) (`lines 200–205, 217–224`):
  `pathQuadraticTerm`, `IsRestrictedPathGBF`,
  `restrictedGBFGraph_adj_iff_of_isRestrictedPathGBF`, `restrictedGBFGraph_isolated_restrictJs`.
* Section IV, Example 1 `\label{ex1}` (`lines 428–453`):
  `example1Partition`, `example1F`, `isRestrictedPathGBF_example1F`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators

/-! ### Variable Partition for Path-Restricted Generalised Boolean Functions -/

/-- A variable partition of $\{0, 1, \dots, m - 1\}$ (`Fin m`) with parameters
$0 \le s \le k \le m - 2$, decomposing the $m$ variable indices into:
* $J = \{j_0, \dots, j_{k-1-s}\} \subseteq \{0, \dots, m - s - 1\}$ (first $k - s$ values of
  `jVar`),
* $J_s = \{j_{k-s}, \dots, j_{k-1}\} = \{m - s, \dots, m - 1\}$ (last $s$ values of `jVar`, as an
  unordered set via injectivity and `hjs_ge`), and
* $I = \{i_0, \dots, i_{m-k-1}\} = \{0, \dots, m - s - 1\} \setminus J$ (`iVar`),
equipped with a path permutation $\pi$ on $\{0, \dots, m - k - 1\}$ and end vertices
$\gamma_1, \gamma_2 \in I$ of the path on $I$. -/
structure PathVariablePartition (m k s : ℕ) where
  /-- The parameter bound $s \le k$. -/
  hs : s ≤ k
  /-- The parameter bound $k + 2 \le m$, ensuring at least two active path variables in $I$. -/
  hk : k + 2 ≤ m
  /-- The embedding of the $k$ restricted variables $j_0, \dots, j_{k-1} \in \mathrm{Fin}(m)$. -/
  jVar : Fin k ↪ Fin m
  /-- The first $k - s$ restricted variables $J = \{j_0, \dots, j_{k-1-s}\}$ lie in
  $\{0, \dots, m - s - 1\}$. -/
  hj_lt : ∀ (β : Fin (k - s)), (jVar ⟨β.val, by omega⟩).val < m - s
  /-- The last $s$ restricted variables $J_s = \{j_{k-s}, \dots, j_{k-1}\}$ all lie in
  $\{m - s, \dots, m - 1\}$ (and therefore equal $\{m - s, \dots, m - 1\}$ as a set by
  injectivity). -/
  hjs_ge : ∀ (α : Fin s), m - s ≤ (jVar ⟨k - s + α.val, by omega⟩).val
  /-- The embedding of the $m - k$ active path variables
  $I = \{i_0, \dots, i_{m-k-1}\} \subseteq \mathrm{Fin}(m)$. -/
  iVar : Fin (m - k) ↪ Fin m
  /-- Every active path variable $i_\alpha \in I$ lies in $\{0, \dots, m - s - 1\}$. -/
  hi_lt : ∀ (α : Fin (m - k)), (iVar α).val < m - s
  /-- The active path variables $I$ are disjoint from the restricted variables $J \cup J_s$. -/
  disjoint_ij : ∀ (α : Fin (m - k)) (β : Fin k), iVar α ≠ jVar β
  /-- Every variable index $v < m - s$ belongs either to $I$ or to
  $J = \{j_0, \dots, j_{k-1-s}\}$. -/
  cover_lt : ∀ (v : Fin m), v.val < m - s →
    (∃ α : Fin (m - k), iVar α = v) ∨ (∃ β : Fin (k - s), jVar ⟨β.val, by omega⟩ = v)
  /-- The path permutation $\pi$ on $\{0, \dots, m - k - 1\}$. -/
  π : Equiv.Perm (Fin (m - k))
  /-- The first end vertex $\gamma_1$ of the path on $I$. -/
  γ₁ : Fin m
  /-- The second end vertex $\gamma_2$ of the path on $I$. -/
  γ₂ : Fin m
  /-- The vertices $\gamma_1$ and $\gamma_2$ are the two end vertices
  $i_{\pi(0)}$ and $i_{\pi(m-k-1)}$ of the path on $I$. -/
  hγ : (γ₁ = iVar (π ⟨0, by omega⟩) ∧ γ₂ = iVar (π ⟨m - k - 1, by omega⟩)) ∨
    (γ₁ = iVar (π ⟨m - k - 1, by omega⟩) ∧ γ₂ = iVar (π ⟨0, by omega⟩))

namespace PathVariablePartition

variable {m k s : ℕ} (P : PathVariablePartition m k s)

/-- The embedding of the first $k - s$ restricted variables
$J = (j_0, \dots, j_{k-1-s}) : \mathrm{Fin}(k - s) \hookrightarrow \mathrm{Fin}(m)$. -/
def restrictJ : Fin (k - s) ↪ Fin m where
  toFun β := P.jVar ⟨β.val, by have := P.hs; omega⟩
  inj' _ _ h := by simpa [Fin.ext_iff] using P.jVar.injective h

theorem restrictJ_def :
    P.restrictJ =
      ⟨fun β ↦ P.jVar ⟨β.val, by have := P.hs; omega⟩, fun _ _ h ↦ by
        simpa [Fin.ext_iff] using P.jVar.injective h⟩ := by
  rfl

@[simp, grind =]
theorem restrictJ_apply (β : Fin (k - s)) :
    P.restrictJ β = P.jVar ⟨β.val, by have := P.hs; omega⟩ := by
  rfl

/-- The embedding of the last $s$ restricted variables
$J_s = (j_{k-s}, \dots, j_{k-1}) : \mathrm{Fin}(s) \hookrightarrow \mathrm{Fin}(m)$. -/
def restrictJs : Fin s ↪ Fin m where
  toFun α := P.jVar ⟨k - s + α.val, by have := P.hs; omega⟩
  inj' _ _ h := by simpa [Fin.ext_iff] using P.jVar.injective h

theorem restrictJs_def :
    P.restrictJs =
      ⟨fun α ↦ P.jVar ⟨k - s + α.val, by have := P.hs; omega⟩, fun _ _ h ↦ by
        simpa [Fin.ext_iff] using P.jVar.injective h⟩ := by
  rfl

@[simp, grind =]
theorem restrictJs_apply (α : Fin s) :
    P.restrictJs α = P.jVar ⟨k - s + α.val, by have := P.hs; omega⟩ := by
  rfl

/-- Every variable in $J_s$ has numerical index at least $m - s$. -/
theorem restrictJs_ge (α : Fin s) :
    m - s ≤ (P.restrictJs α).val :=
  P.hjs_ge α

/-- The restricted sets $J$ and $J_s$ are disjoint. -/
theorem restrictJ_ne_restrictJs (β : Fin (k - s)) (α : Fin s) :
    P.restrictJ β ≠ P.restrictJs α := by
  intro h
  have hlt := P.hj_lt β
  have hge := P.hjs_ge α
  have hval : (P.restrictJ β).val = (P.restrictJs α).val := congrArg Fin.val h
  rw [restrictJ_apply, restrictJs_apply] at hval
  omega

/-- Because `P.restrictJs : Fin s ↪ Fin m` is an injection into the $s$-element upper block
$\{m - s, \dots, m - 1\}$, every variable index $v \ge m - s$ lies in the image of
`P.restrictJs`. -/
theorem exists_restrictJs_eq_of_le {v : Fin m} (hv : m - s ≤ v.val) :
    ∃ α : Fin s, P.restrictJs α = v := by
  have hs_le_m : s ≤ m := by have := P.hs; have := P.hk; omega
  let φ : Fin s → Fin s := fun α ↦
    ⟨(P.restrictJs α).val - (m - s), by
      have hge := P.restrictJs_ge α
      have hlt := (P.restrictJs α).isLt
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro α₁ α₂ h
    have hval : (P.restrictJs α₁).val - (m - s) = (P.restrictJs α₂).val - (m - s) :=
      congrArg Fin.val h
    have hge₁ := P.restrictJs_ge α₁
    have hge₂ := P.restrictJs_ge α₂
    exact P.restrictJs.injective (Fin.ext (by omega))
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  obtain ⟨α, hα⟩ := hφ_surj ⟨v.val - (m - s), by have := v.isLt; omega⟩
  refine ⟨α, Fin.ext ?_⟩
  have hval : (P.restrictJs α).val - (m - s) = v.val - (m - s) := congrArg Fin.val hα
  have hge := P.restrictJs_ge α
  omega

/-- Set equality $J_s = \{m - s, \dots, m - 1\}$ matching `main.tex:214`. -/
theorem range_restrictJs :
    Set.range P.restrictJs = {v : Fin m | m - s ≤ v.val} := by
  ext v
  constructor
  · rintro ⟨α, rfl⟩
    exact P.restrictJs_ge α
  · intro hv
    exact P.exists_restrictJs_eq_of_le hv

/-- Every variable index $v \in \mathrm{Fin}(m)$ belongs either to the active path variables $I$ or
to the restricted variables $J \cup J_s$. -/
theorem cover_univ (v : Fin m) :
    (∃ α : Fin (m - k), P.iVar α = v) ∨ (∃ β : Fin k, P.jVar β = v) := by
  by_cases hv : v.val < m - s
  · rcases P.cover_lt v hv with ⟨α, hα⟩ | ⟨β, hβ⟩
    · exact Or.inl ⟨α, hα⟩
    · exact Or.inr ⟨⟨β.val, by have := P.hs; omega⟩, hβ⟩
  · push Not at hv
    obtain ⟨α, hα⟩ := P.exists_restrictJs_eq_of_le hv
    exact Or.inr ⟨⟨k - s + α.val, by have := P.hs; omega⟩, hα⟩

/-- If two vectors $x, y : \mathrm{Fin}(m) \to R$ agree on $I$ and on $J$, then they agree on all
coordinates $v < m - s$. -/
theorem eq_of_lt_of_eq_on_iVar_restrictJ {R : Type*} {x y : Fin m → R}
    (hI : ∀ α : Fin (m - k), x (P.iVar α) = y (P.iVar α))
    (hJ : ∀ β : Fin (k - s), x (P.restrictJ β) = y (P.restrictJ β))
    {v : Fin m} (hv : v.val < m - s) :
    x v = y v := by
  rcases P.cover_lt v hv with ⟨α, rfl⟩ | ⟨β, rfl⟩
  · exact hI α
  · exact hJ β

/-- If two vectors $x, y : \mathrm{Fin}(m) \to R$ agree on $I$, $J$, and $J_s$, then $x = y$. -/
theorem eq_of_eq_on_partition {R : Type*} {x y : Fin m → R}
    (hI : ∀ α : Fin (m - k), x (P.iVar α) = y (P.iVar α))
    (hJ : ∀ β : Fin (k - s), x (P.restrictJ β) = y (P.restrictJ β))
    (hJs : ∀ α : Fin s, x (P.restrictJs α) = y (P.restrictJs α)) :
    x = y := by
  ext v
  by_cases hv : v.val < m - s
  · exact P.eq_of_lt_of_eq_on_iVar_restrictJ hI hJ hv
  · push Not at hv
    obtain ⟨α, rfl⟩ := P.exists_restrictJs_eq_of_le hv
    exact hJs α

/-- The oriented path permutation on $\{0, \dots, m - k - 1\}$, matching $\pi$ when
$\gamma_1 = i_{\pi(0)}$ and reversing $\pi$ when $\gamma_1 = i_{\pi(m-k-1)}$, so that index $0$
always maps to $\gamma_1$ and index $m - k - 1$ always maps to $\gamma_2$. -/
def activePathPerm : Equiv.Perm (Fin (m - k)) :=
  if P.γ₁ = P.iVar (P.π ⟨0, by have := P.hk; omega⟩) ∧
      P.γ₂ = P.iVar (P.π ⟨m - k - 1, by have := P.hk; omega⟩) then
    P.π
  else
    Fin.revPerm.trans P.π

theorem activePathPerm_def :
    P.activePathPerm =
      if P.γ₁ = P.iVar (P.π ⟨0, by have := P.hk; omega⟩) ∧
          P.γ₂ = P.iVar (P.π ⟨m - k - 1, by have := P.hk; omega⟩) then
        P.π
      else
        Fin.revPerm.trans P.π := by
  rfl

/-- Under `P.activePathPerm`, index $0$ maps via `P.iVar` to the first end vertex $\gamma_1$. -/
@[simp]
theorem iVar_activePathPerm_zero :
    P.iVar (P.activePathPerm ⟨0, by have := P.hk; omega⟩) = P.γ₁ := by
  rw [activePathPerm_def]
  split_ifs with h
  · exact h.1.symm
  · rcases P.hγ with h1 | h2
    · exact absurd h1 h
    · simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [h2.1]
      congr 2

/-- Under `P.activePathPerm`, index $m - k - 1$ maps via `P.iVar` to the second end vertex
$\gamma_2$. -/
@[simp]
theorem iVar_activePathPerm_last :
    P.iVar (P.activePathPerm ⟨m - k - 1, by have := P.hk; omega⟩) = P.γ₂ := by
  rw [activePathPerm_def]
  split_ifs with h
  · exact h.2.symm
  · rcases P.hγ with h1 | h2
    · exact absurd h1 h
    · simp only [Equiv.trans_apply, Fin.revPerm_apply]
      rw [h2.2]
      congr 2; ext; simp only [Fin.val_rev]; have := P.hk; omega

/-- The end vertices $\gamma_1$ and $\gamma_2$ are distinct. -/
theorem γ₁_ne_γ₂ : P.γ₁ ≠ P.γ₂ := by
  rw [← P.iVar_activePathPerm_zero, ← P.iVar_activePathPerm_last]
  intro h
  have h2 : (0 : ℕ) = m - k - 1 :=
    congrArg Fin.val (P.activePathPerm.injective (P.iVar.injective h))
  have := P.hk
  omega

/-- The first end vertex $\gamma_1$ is disjoint from all restricted variables $j_\beta$. -/
theorem γ₁_ne_jVar (β : Fin k) : P.γ₁ ≠ P.jVar β := by
  rw [← P.iVar_activePathPerm_zero]
  exact P.disjoint_ij _ β

/-- The second end vertex $\gamma_2$ is disjoint from all restricted variables $j_\beta$. -/
theorem γ₂_ne_jVar (β : Fin k) : P.γ₂ ≠ P.jVar β := by
  rw [← P.iVar_activePathPerm_last]
  exact P.disjoint_ij _ β

end PathVariablePartition

/-- The canonical restricted variable embedding $\mathrm{Fin}(k) \hookrightarrow \mathrm{Fin}(m)$
mapping $\{0, \dots, k - s - 1\}$ to $\{0, \dots, k - s - 1\}$ and $\{k - s, \dots, k - 1\}$ to
$\{m - s, \dots, m - 1\}$. -/
def canonicalJVar (m k s : ℕ) (hk : k + 2 ≤ m) : Fin k ↪ Fin m where
  toFun β := if β.val < k - s then ⟨β.val, by omega⟩ else ⟨m - k + β.val, by omega⟩
  inj' β₁ β₂ h := by
    have hval : (if β₁.val < k - s then (⟨β₁.val, by omega⟩ : Fin m)
        else ⟨m - k + β₁.val, by omega⟩).val =
      (if β₂.val < k - s then (⟨β₂.val, by omega⟩ : Fin m)
        else ⟨m - k + β₂.val, by omega⟩).val := congrArg Fin.val h
    ext
    by_cases h1 : β₁.val < k - s <;> by_cases h2 : β₂.val < k - s <;>
      simp only [h1, h2, ↓reduceIte] at hval <;> omega

/-- The canonical active path variable embedding
$\mathrm{Fin}(m - k) \hookrightarrow \mathrm{Fin}(m)$ mapping $\alpha \mapsto k - s + \alpha$. -/
def canonicalIVar (m k s : ℕ) (hs : s ≤ k) : Fin (m - k) ↪ Fin m where
  toFun α := ⟨k - s + α.val, by omega⟩
  inj' _ _ h := by simpa [Fin.ext_iff] using h

/-- The canonical contiguous variable partition for parameters $0 \le s \le k \le m - 2$, taking
$J = \{0, \dots, k - s - 1\}$, $I = \{k - s, \dots, m - s - 1\}$,
$J_s = \{m - s, \dots, m - 1\}$, $\pi = \mathrm{id}$, $\gamma_1 = k - s$, and
$\gamma_2 = m - s - 1$. -/
def canonicalPathVariablePartition (m k s : ℕ) (hs : s ≤ k) (hk : k + 2 ≤ m) :
    PathVariablePartition m k s where
  hs := hs
  hk := hk
  jVar := canonicalJVar m k s hk
  hj_lt := fun β ↦ by
    change (if β.val < k - s then (⟨β.val, by omega⟩ : Fin m)
      else ⟨m - k + β.val, by omega⟩).val < m - s
    rw [ite_eq_left β.isLt]; dsimp; omega
  hjs_ge := fun α ↦ by
    change m - s ≤ (if k - s + α.val < k - s then (⟨k - s + α.val, by omega⟩ : Fin m)
      else ⟨m - k + (k - s + α.val), by omega⟩).val
    have hnot : ¬ (k - s + α.val < k - s) := by omega
    rw [ite_eq_right hnot]; dsimp; omega
  iVar := canonicalIVar m k s hs
  hi_lt := fun α ↦ by change k - s + α.val < m - s; omega
  disjoint_ij := fun α β h ↦ by
    change (⟨k - s + α.val, by omega⟩ : Fin m) =
      (if β.val < k - s then ⟨β.val, by omega⟩ else ⟨m - k + β.val, by omega⟩) at h
    by_cases hlt : β.val < k - s
    · rw [ite_eq_left hlt] at h
      have hval : k - s + α.val = β.val := congrArg Fin.val h; omega
    · rw [ite_eq_right hlt] at h
      have hval : k - s + α.val = m - k + β.val := congrArg Fin.val h; omega
  cover_lt := fun v hv ↦ by
    by_cases hlt : v.val < k - s
    · refine Or.inr ⟨⟨v.val, hlt⟩, ?_⟩
      change (if v.val < k - s then (⟨v.val, by omega⟩ : Fin m)
        else ⟨m - k + v.val, by omega⟩) = v
      rw [ite_eq_left hlt]
    · refine Or.inl ⟨⟨v.val - (k - s), by omega⟩, ?_⟩
      ext; change k - s + (v.val - (k - s)) = v.val; omega
  π := Equiv.refl _
  γ₁ := ⟨k - s, by omega⟩
  γ₂ := ⟨m - s - 1, by omega⟩
  hγ := Or.inl ⟨Fin.ext (by change k - s = k - s + 0; omega),
    Fin.ext (by change m - s - 1 = k - s + (m - k - 1); omega)⟩

@[simp]
theorem canonicalPathVariablePartition_iVar (m k s : ℕ) (hs : s ≤ k) (hk : k + 2 ≤ m)
    (α : Fin (m - k)) :
    (canonicalPathVariablePartition m k s hs hk).iVar α = ⟨k - s + α.val, by omega⟩ := by
  rfl

@[simp]
theorem canonicalPathVariablePartition_π (m k s : ℕ) (hs : s ≤ k) (hk : k + 2 ≤ m) :
    (canonicalPathVariablePartition m k s hs hk).π = Equiv.refl _ := by
  rfl

/-- The variable partition for $m = 4, k = 2, s = 1$ with $J = \{0\}$, $J_s = \{3\}$,
$I = \{1, 2\}$, and path end vertices $\gamma_1 = 2$ and $\gamma_2 = 1$. -/
def example1Partition : PathVariablePartition 4 2 1 :=
  { canonicalPathVariablePartition 4 2 1 (by decide) (by decide) with
    γ₁ := ⟨2, by decide⟩
    γ₂ := ⟨1, by decide⟩
    hγ := Or.inr ⟨rfl, rfl⟩ }

@[simp]
theorem example1Partition_jVar_zero : example1Partition.jVar 0 = 0 := by rfl

@[simp]
theorem example1Partition_jVar_one : example1Partition.jVar 1 = 3 := by rfl

@[simp]
theorem example1Partition_iVar_zero : example1Partition.iVar 0 = 1 := by rfl

@[simp]
theorem example1Partition_iVar_one : example1Partition.iVar 1 = 2 := by rfl

@[simp]
theorem example1Partition_γ₁ : example1Partition.γ₁ = 2 := by rfl

@[simp]
theorem example1Partition_γ₂ : example1Partition.γ₂ = 1 := by rfl

/-! ### Path Quadratic Form and Restricted Path-Plus-Linear Generalised Boolean Functions -/

/-- The path quadratic form $(q / 2) \sum_{\beta=0}^{m-k-2} x_{i_{\pi(\beta)}} x_{i_{\pi(\beta+1)}}$
on the active path variables $I = \{i_0, \dots, i_{m-k-1}\}$ of a `PathVariablePartition`. -/
def pathQuadraticTerm {m k s : ℕ} (P : PathVariablePartition m k s) (q : ℕ)
    (x : Fin m → ZMod 2) : ZMod q :=
  ∑ β : Fin (m - k - 1),
    halfScale q
      (x (P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩)) *
        x (P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩)))

theorem pathQuadraticTerm_def {m k s : ℕ} (P : PathVariablePartition m k s) (q : ℕ)
    (x : Fin m → ZMod 2) :
    pathQuadraticTerm P q x =
      ∑ β : Fin (m - k - 1),
        halfScale q
          (x (P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩)) *
            x (P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩))) := by
  rfl

/-- Reversing the orientation of the path permutation $\pi$ to `P.activePathPerm` leaves
`pathQuadraticTerm P q x` invariant. -/
theorem pathQuadraticTerm_eq_sum_activePathPerm {m k s : ℕ} (P : PathVariablePartition m k s)
    (q : ℕ) (x : Fin m → ZMod 2) :
    pathQuadraticTerm P q x =
      ∑ β : Fin (m - k - 1),
        halfScale q
          (x (P.iVar (P.activePathPerm ⟨β.val, by have := P.hk; omega⟩)) *
            x (P.iVar (P.activePathPerm ⟨β.val + 1, by have := P.hk; omega⟩))) := by
  rw [pathQuadraticTerm_def]
  have hperm : P.activePathPerm = P.π ∨ P.activePathPerm = Fin.revPerm.trans P.π := by
    rw [PathVariablePartition.activePathPerm_def]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hperm with hEq | hRev
  · simp only [hEq]
  · simp only [hRev, Equiv.trans_apply, Fin.revPerm_apply]
    rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (m - k - 1)))]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Fin.revPerm_apply]
    have h1 : (⟨β.rev.val, by have := P.hk; omega⟩ : Fin (m - k)) =
        (⟨β.val + 1, by have := P.hk; omega⟩ : Fin (m - k)).rev := by
      ext; simp only [Fin.val_rev]; have := β.isLt; have := P.hk; omega
    have h2 : (⟨β.rev.val + 1, by have := P.hk; omega⟩ : Fin (m - k)) =
        (⟨β.val, by have := P.hk; omega⟩ : Fin (m - k)).rev := by
      ext; simp only [Fin.val_rev]; have := β.isLt; have := P.hk; omega
    rw [h1, h2, mul_comm]

/-- A generalised Boolean function $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ satisfies the restricted
path-plus-linear decomposition with respect to `P : PathVariablePartition m k s` if for every
assignment $\mathbf{e} \in \mathbb{Z}_2^{k-s}$ to the restricted variables $J$, its restriction
$f|_{\mathbf{x}_J = \mathbf{e}}$ equals the path quadratic form on $I$ plus an affine combination
of the variables in $I$ and $J_s$:
$$f|_{\mathbf{x}_J = \mathbf{e}}(x) =
  \frac{q}{2} \sum_{\beta=0}^{m-k-2} x_{i_{\pi(\beta)}} x_{i_{\pi(\beta+1)}}
  + \sum_{\beta=0}^{m-k-1} u_\beta(\mathbf{e}) x_{i_\beta}
  + \sum_{\beta=0}^{s-1} v_\beta(\mathbf{e}) x_{j_{k-s+\beta}} + v_0(\mathbf{e}).$$ -/
def IsRestrictedPathGBF {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) : Prop :=
  ∃ (u : (Fin (k - s) → ZMod 2) → Fin (m - k) → ZMod q)
    (v : (Fin (k - s) → ZMod 2) → Fin s → ZMod q)
    (v₀ : (Fin (k - s) → ZMod 2) → ZMod q),
    ∀ x : Fin m → ZMod 2,
      let e : Fin (k - s) → ZMod 2 := fun β ↦ x (P.restrictJ β)
      f x = pathQuadraticTerm P q x +
        (∑ β : Fin (m - k), u e β * ((x (P.iVar β)).val : ZMod q)) +
        (∑ β : Fin s, v e β * ((x (P.restrictJs β)).val : ZMod q)) +
        v₀ e

theorem isRestrictedPathGBF_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) :
    IsRestrictedPathGBF P f =
      (∃ (u : (Fin (k - s) → ZMod 2) → Fin (m - k) → ZMod q)
        (v : (Fin (k - s) → ZMod 2) → Fin s → ZMod q)
        (v₀ : (Fin (k - s) → ZMod 2) → ZMod q),
        ∀ x : Fin m → ZMod 2,
          let e : Fin (k - s) → ZMod 2 := fun β ↦ x (P.restrictJ β)
          f x = pathQuadraticTerm P q x +
            (∑ β : Fin (m - k), u e β * ((x (P.iVar β)).val : ZMod q)) +
            (∑ β : Fin s, v e β * ((x (P.restrictJs β)).val : ZMod q)) +
            v₀ e) := by
  rfl

/-! ### Graph-Theoretic Characterization of `IsRestrictedPathGBF` -/

private lemma gbfQuadCoeff_add' {m q : ℕ} (f g : GBF m q) (u v : Fin m) :
    gbfQuadCoeff (fun x ↦ f x + g x) u v = gbfQuadCoeff f u v + gbfQuadCoeff g u v :=
  gbfQuadCoeff_add f g u v

private lemma gbfQuadCoeff_sum {ι : Type*} {m q : ℕ} (S : Finset ι) (g : ι → GBF m q)
    (u v : Fin m) :
    gbfQuadCoeff (fun x ↦ ∑ i ∈ S, g i x) u v = ∑ i ∈ S, gbfQuadCoeff (g i) u v := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [gbfQuadCoeff_def]
  · intro a S ha ih
    simp only [Finset.sum_insert ha]
    rw [gbfQuadCoeff_add', ih]

private lemma halfScale_mul_eq (q : ℕ) (a b : ZMod 2) :
    halfScale q (a * b) = ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) * (b.val : ZMod q) := by
  have hmul : (a * b).val = a.val * b.val := by fin_cases a <;> fin_cases b <;> rfl
  rw [halfScale_def, hmul, Nat.cast_mul, Nat.cast_mul, mul_assoc]

private lemma gbfQuadCoeff_pathQuadraticTerm {m k s q : ℕ} (P : PathVariablePartition m k s)
    {u v : Fin m} (huv : u ≠ v) :
    gbfQuadCoeff (pathQuadraticTerm P q) u v =
      ∑ β : Fin (m - k - 1),
        if (u = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩) ∧
            v = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩)) ∨
          (u = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩) ∧
            v = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩)) then
          halfScale q 1
        else 0 := by
  have hfun : pathQuadraticTerm P q =
      fun x ↦ ∑ β : Fin (m - k - 1),
        ((q / 2 : ℕ) : ZMod q) *
          ((x (P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩))).val : ZMod q) *
          ((x (P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩))).val : ZMod q) := by
    ext x
    rw [pathQuadraticTerm_def]
    refine Finset.sum_congr rfl fun β _ ↦ halfScale_mul_eq q _ _
  rw [hfun, gbfQuadCoeff_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hne : P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩) ≠
      P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩) := by
    intro h
    have hval : β.val = β.val + 1 := congrArg Fin.val (P.π.injective (P.iVar.injective h))
    omega
  rw [gbfQuadCoeff_quad ((q / 2 : ℕ) : ZMod q) hne huv, halfScale_one]

private lemma path_edge_unique {m k s : ℕ} (P : PathVariablePartition m k s) {u v : Fin m}
    {β₁ β₂ : Fin (m - k - 1)}
    (h₁ : (u = P.iVar (P.π ⟨β₁.val, by have := P.hk; omega⟩) ∧
        v = P.iVar (P.π ⟨β₁.val + 1, by have := P.hk; omega⟩)) ∨
      (u = P.iVar (P.π ⟨β₁.val + 1, by have := P.hk; omega⟩) ∧
        v = P.iVar (P.π ⟨β₁.val, by have := P.hk; omega⟩)))
    (h₂ : (u = P.iVar (P.π ⟨β₂.val, by have := P.hk; omega⟩) ∧
        v = P.iVar (P.π ⟨β₂.val + 1, by have := P.hk; omega⟩)) ∨
      (u = P.iVar (P.π ⟨β₂.val + 1, by have := P.hk; omega⟩) ∧
        v = P.iVar (P.π ⟨β₂.val, by have := P.hk; omega⟩))) :
    β₁ = β₂ := by
  have hinj : Function.Injective (fun α : Fin (m - k) ↦ P.iVar (P.π α)) :=
    P.iVar.injective.comp P.π.injective
  rcases h₁ with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h₂ with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · have h1 := congrArg Fin.val (hinj (hu1.symm.trans hu2))
    exact Fin.ext h1
  · have h1 := congrArg Fin.val (hinj (hu1.symm.trans hu2))
    have h2 := congrArg Fin.val (hinj (hv1.symm.trans hv2))
    dsimp at h1 h2; omega
  · have h1 := congrArg Fin.val (hinj (hu1.symm.trans hu2))
    have h2 := congrArg Fin.val (hinj (hv1.symm.trans hv2))
    dsimp at h1 h2; omega
  · have h1 := congrArg Fin.val (hinj (hv1.symm.trans hv2))
    exact Fin.ext h1

/-- Section II-B and Lemma 2 graph characterization: if $f$ satisfies `IsRestrictedPathGBF P f`
with even $q \ge 2$, then for every assignment $\mathbf{e} \in \mathbb{Z}_2^{k-s}$ to the
restricted variables $J$, two vertices $u, v \notin J$ are adjacent in the intrinsic restricted
graph `restrictedGBFGraph f P.restrictJ e` if and only if they are consecutive vertices along the
path $i_{\pi(0)} - i_{\pi(1)} - \dots - i_{\pi(m-k-1)}$ on $I$. -/
theorem restrictedGBFGraph_adj_iff_of_isRestrictedPathGBF {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (e : Fin (k - s) → ZMod 2)
    (u v : {w : Fin m // w ∉ Set.range P.restrictJ}) :
    (restrictedGBFGraph f P.restrictJ e).Adj u v ↔
      ∃ β : Fin (m - k - 1),
        (u.1 = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩) ∧
          v.1 = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩)) ∨
        (u.1 = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩) ∧
          v.1 = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩)) := by
  rcases hf with ⟨uCoeff, vCoeff, v₀, hf_eq⟩
  have hrest_eq : restrictGBF f P.restrictJ e =
      fun x ↦ pathQuadraticTerm P q x +
        (∑ β : Fin (m - k), uCoeff e β * ((x (P.iVar β)).val : ZMod q)) +
        (∑ β : Fin s, vCoeff e β * ((x (P.restrictJs β)).val : ZMod q)) + v₀ e := by
    ext x
    rw [restrictGBF_apply]
    have hfx := hf_eq (substVec P.restrictJ e x)
    dsimp only at hfx
    have he_eq : (fun β ↦ substVec P.restrictJ e x (P.restrictJ β)) = e := by
      ext β; exact substVec_apply_map P.restrictJ e x β
    have hi_eq : ∀ α : Fin (m - k), substVec P.restrictJ e x (P.iVar α) = x (P.iVar α) := by
      intro α
      exact substVec_apply_of_forall_ne P.restrictJ e x fun β ↦ (P.disjoint_ij α _).symm
    have hjs_eq : ∀ α : Fin s, substVec P.restrictJ e x (P.restrictJs α) = x (P.restrictJs α) := by
      intro α
      exact substVec_apply_of_forall_ne P.restrictJ e x fun β ↦ P.restrictJ_ne_restrictJs β α
    have hQ : pathQuadraticTerm P q (substVec P.restrictJ e x) = pathQuadraticTerm P q x := by
      rw [pathQuadraticTerm_def, pathQuadraticTerm_def]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hi_eq, hi_eq]
    rw [hfx, he_eq, hQ]
    congr 1; congr 1
    · congr 1; exact Finset.sum_congr rfl fun β _ ↦ by rw [hi_eq]
    · exact Finset.sum_congr rfl fun β _ ↦ by rw [hjs_eq]
  have hqc_of_ne : u.1 ≠ v.1 →
      gbfQuadCoeff (restrictGBF f P.restrictJ e) u.1 v.1 =
        gbfQuadCoeff (pathQuadraticTerm P q) u.1 v.1 := fun huv ↦ by
    rw [hrest_eq, gbfQuadCoeff_add', gbfQuadCoeff_add', gbfQuadCoeff_add',
      gbfQuadCoeff_const, add_zero]
    have hl1 : gbfQuadCoeff
        (fun x ↦ ∑ β : Fin (m - k), uCoeff e β * ((x (P.iVar β)).val : ZMod q)) u.1 v.1 = 0 := by
      rw [gbfQuadCoeff_sum]
      exact Finset.sum_eq_zero fun β _ ↦ gbfQuadCoeff_linear (uCoeff e β) (P.iVar β) huv
    have hl2 : gbfQuadCoeff
        (fun x ↦ ∑ β : Fin s, vCoeff e β * ((x (P.restrictJs β)).val : ZMod q)) u.1 v.1 = 0 := by
      rw [gbfQuadCoeff_sum]
      exact Finset.sum_eq_zero fun β _ ↦ gbfQuadCoeff_linear (vCoeff e β) (P.restrictJs β) huv
    rw [hl1, hl2, add_zero, add_zero]
  rw [restrictedGBFGraph_adj]
  constructor
  · rintro ⟨huv, hne⟩
    rw [hqc_of_ne huv, gbfQuadCoeff_pathQuadraticTerm P huv] at hne
    by_contra hno
    have hsum0 :
        (∑ β : Fin (m - k - 1),
          if (u.1 = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩) ∧
              v.1 = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩)) ∨
            (u.1 = P.iVar (P.π ⟨β.val + 1, by have := P.hk; omega⟩) ∧
              v.1 = P.iVar (P.π ⟨β.val, by have := P.hk; omega⟩)) then
            halfScale q 1
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      exact ite_eq_right fun hcond ↦ hno ⟨β, hcond⟩
    exact hne hsum0
  · rintro ⟨β₀, hβ₀⟩
    have huv : u.1 ≠ v.1 := by
      intro heq
      have hinj : Function.Injective (fun α : Fin (m - k) ↦ P.iVar (P.π α)) :=
        P.iVar.injective.comp P.π.injective
      rcases hβ₀ with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hval : β₀.val = β₀.val + 1 := congrArg Fin.val (hinj (hu.symm.trans (heq.trans hv)))
        omega
      · have hval : β₀.val + 1 = β₀.val := congrArg Fin.val (hinj (hu.symm.trans (heq.trans hv)))
        omega
    refine ⟨huv, ?_⟩
    rw [hqc_of_ne huv, gbfQuadCoeff_pathQuadraticTerm P huv]
    rw [Finset.sum_eq_single β₀]
    · rw [ite_eq_left hβ₀]
      intro hz
      exact one_ne_zero ((halfScale_eq_zero_iff hq hq2 1).mp hz)
    · intro β _ hne
      exact ite_eq_right fun hβ ↦ hne (path_edge_unique P hβ hβ₀)
    · intro hmem
      exact absurd (Finset.mem_univ β₀) hmem

/-- Every vertex in $J_s$ is isolated (has no incident edges) in the restricted graph
`restrictedGBFGraph f P.restrictJ e`. -/
theorem restrictedGBFGraph_isolated_restrictJs {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (e : Fin (k - s) → ZMod 2) (α : Fin s)
    (w : {v : Fin m // v ∉ Set.range P.restrictJ}) :
    ¬(restrictedGBFGraph f P.restrictJ e).Adj
      ⟨P.restrictJs α, by rintro ⟨β, hβ⟩; exact P.restrictJ_ne_restrictJs β α hβ⟩ w := by
  rw [restrictedGBFGraph_adj_iff_of_isRestrictedPathGBF P hf hq hq2 e]
  rintro ⟨β, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact P.disjoint_ij _ _ h1.symm
  · exact P.disjoint_ij _ _ h1.symm

/-! ### Example 1 Base Function ($m = 4, k = 2, s = 1, q = 2$) -/

/-- The Boolean function $f(x_0, x_1, x_2, x_3) = x_0 x_1 + x_0 x_2 + x_0 x_3 + x_1 x_2 + x_1 + x_2$
on $m = 4$ binary variables over $\mathbb{Z}_2$ from Example 1 (`main.tex:429`). -/
def example1F : GBF 4 2 :=
  fun x ↦ x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 + x 2

theorem example1F_def :
    example1F = fun x ↦ x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 + x 2 := by
  rfl

@[simp, grind =]
theorem example1F_apply (x : Fin 4 → ZMod 2) :
    example1F x = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 + x 2 := by
  rfl

/-- The Boolean function `example1F` satisfies `IsRestrictedPathGBF example1Partition`. -/
theorem isRestrictedPathGBF_example1F :
    IsRestrictedPathGBF example1Partition example1F := by
  refine ⟨fun e _ ↦ e 0 + 1, fun e _ ↦ e 0, fun _ ↦ 0, fun x ↦ ?_⟩
  dsimp only
  rw [example1F_apply, pathQuadraticTerm_def]
  have h1 : (∑ β : Fin (4 - 2 - 1),
      halfScale 2
        (x (example1Partition.iVar (example1Partition.π ⟨β.val, by omega⟩)) *
          x (example1Partition.iVar (example1Partition.π ⟨β.val + 1, by omega⟩)))) =
      x 1 * x 2 := by
    rw [Fin.sum_univ_one, halfScale_two]; rfl
  have h2 : (∑ β : Fin (4 - 2),
      (x (example1Partition.restrictJ 0) + 1) *
        ((x (example1Partition.iVar β)).val : ZMod 2)) =
      (x 0 + 1) * x 1 + (x 0 + 1) * x 2 := by
    rw [Fin.sum_univ_two]; simp only [ZMod.natCast_zmod_val]; rfl
  have h3 : (∑ β : Fin 1,
      x (example1Partition.restrictJ 0) *
        ((x (example1Partition.restrictJs β)).val : ZMod 2)) =
      x 0 * x 3 := by
    rw [Fin.sum_univ_one]; simp only [ZMod.natCast_zmod_val]; rfl
  rw [h1, h2, h3, add_zero]
  ring

end Papers.arxiv_2301_02144
