module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Rolfes, Robert Schüler, Marc Christian
   Zimmermann, "Bounds on polarization problems on compact sets via mixed integer programming",
   arXiv:2303.10101, https://arxiv.org/abs/2303.10101. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10101.ControlFunctions
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Mixed Integer Programming Bounding Hierarchy and Binary Upper Bound

Section 3.1 (main bounding hierarchy and binary-variable reduction) of Jan Rolfes, Robert Schüler,
and Marc Christian Zimmermann, *Bounds on polarization problems on compact sets via mixed integer
programming* (arXiv:2303.10101):

- **Weight-vector to multiset bridge**: `configOfWeights` maps integer weight vectors
  $y \in \mathbb{N}^\Lambda$ with $\sum_{c \in \Lambda} y_c = N$ to $N$-point multisets supported
  on $\Lambda$, with cardinality, support, potential, finiteness, and binary-weight equivalences.
- **MIP bounding programs and optimal values**: feasible sets and optimal values (`sSup` of
  feasible $x$) for the lower bound, intermediate lower bound, intermediate upper bound, and upper
  bound programs, together with their binary-variable counterparts ($y_c \in \{0, 1\}$).
- **Discretization lemmas**: lower-bound constraint discretization (`lemma_lower_bound`,
  `lemma_lower_bound_multiset`) and upper-bound configuration discretization (`lemma_upper_bound`,
  `lemma_upper_bound_weights`).
- **Attainment (`IsGreatest`)**: attainment of the maximum for all seven bounding programs.
- **Main bounding hierarchy & binary reductions**: the four-step inequality chain bracketing
  $\mathcal{P}_f(A)$ (`mip_hierarchy`), binary lower bound (`mipLowerBinaryVal_le_mipLowerVal`),
  greedy distinct-point discretization for $(\varepsilon, N)$-nets (`lemma_upper_bound_binary`),
  and the binary upper bound (`mipUpperInterVal_le_mipUpperBinaryVal`).

All proofs use standard Lean axioms only.

## Main declarations

- `configOfWeights`, `card_configOfWeights`, `mem_configOfWeights`,
  `configOfWeights_mem_multisetConfig`, `potential_configOfWeights`,
  `exists_weights_of_mem_multisetConfig`, `exists_binary_weights_of_finset`,
  `exists_weights_sum_eq`, `exists_binary_weights_sum_eq`, `finite_weights_sum_eq`
- `mipLowerFeasible`, `mipLowerVal`, `mipLowerInterFeasible`, `mipLowerInterVal`,
  `mipUpperInterFeasible`, `mipUpperInterVal`, `mipUpperFeasible`, `mipUpperVal`
- `mipLowerBinaryFeasible`, `mipLowerBinaryVal`, `mipLowerInterBinaryFeasible`,
  `mipLowerInterBinaryVal`, `mipUpperBinaryFeasible`, `mipUpperBinaryVal`
- `lemma_lower_bound`, `lemma_lower_bound_multiset`, `lemma_upper_bound`,
  `lemma_upper_bound_weights`
- `isGreatest_mipLower`, `isGreatest_mipLowerInter`, `isGreatest_mipUpperInter`,
  `isGreatest_mipUpper`, `isGreatest_mipLowerBinary`, `isGreatest_mipLowerInterBinary`,
  `isGreatest_mipUpperBinary`
- `mip_hierarchy`, `mipLowerBinaryVal_le_mipLowerVal`, `lemma_upper_bound_binary`,
  `mipUpperInterVal_le_mipUpperBinaryVal`

## Source correspondence

- Section 3.1 (`sn-article.tex`, lines 435–546):
  `lemma:lower_bound`, `lemma:upper_bound`, `thm:hierarchy` (`prob:lower_bound`,
  `prob:lower_bound_inter`, `prob:upper_bound_inter`, `prob:upper_bound`), binary lower-bound
  remark, and Proposition `prob:binary`.

## Formalization Notes

None for these Section 3.1 results.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology

variable {n : ℕ}

section WeightBridge

/-- Converts a nonnegative integer weight vector $y : \Lambda \to \mathbb{N}$ on a finite sample
$\Lambda \subseteq \mathbb{R}^n$ into the multiset configuration assigning multiplicity $y_c$ to
each $c \in \Lambda$. -/
def configOfWeights (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ) :
    Multiset (EuclideanSpace ℝ (Fin n)) :=
  ∑ c : Λ, Multiset.replicate (y c) c.1

theorem configOfWeights_def (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ) :
    configOfWeights Λ y = ∑ c : Λ, Multiset.replicate (y c) c.1 := by
  rfl

@[simp]
theorem card_configOfWeights (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ) :
    (configOfWeights Λ y).card = ∑ c : Λ, y c := by
  rw [configOfWeights_def, Multiset.card_sum]; simp

@[simp]
theorem mem_configOfWeights {Λ : Finset (EuclideanSpace ℝ (Fin n))} {y : Λ → ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ configOfWeights Λ y ↔ ∃ c : Λ, 0 < y c ∧ c.1 = x := by
  rw [configOfWeights_def]
  constructor
  · intro hx
    obtain ⟨c, _, hxc⟩ := (Multiset.mem_sum (s := Finset.univ)).1 hx
    obtain ⟨hyne, hceq⟩ := Multiset.mem_replicate.1 hxc
    exact ⟨c, Nat.pos_of_ne_zero hyne, hceq.symm⟩
  · rintro ⟨c, hypos, rfl⟩
    exact (Multiset.mem_sum (s := Finset.univ)).2
      ⟨c, Finset.mem_univ c, Multiset.mem_replicate.2 ⟨hypos.ne', rfl⟩⟩

theorem configOfWeights_mem_multisetConfig {Λ : Finset (EuclideanSpace ℝ (Fin n))} {y : Λ → ℕ}
    {N : ℕ} (hy : ∑ c : Λ, y c = N) :
    configOfWeights Λ y ∈ multisetConfig (Λ : Set (EuclideanSpace ℝ (Fin n))) N := by
  refine mem_multisetConfig.2 ⟨by rw [card_configOfWeights, hy], fun x hx ↦ ?_⟩
  obtain ⟨c, _, rfl⟩ := mem_configOfWeights.1 hx
  exact c.2

/-- Evaluating the multiset sum of a real-valued function $h$ over `configOfWeights Λ y` yields
the weighted sum $\sum_{c \in \Lambda} y_c \cdot h(c)$. -/
theorem map_sum_configOfWeights (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    ((configOfWeights Λ y).map h).sum = ∑ c : Λ, (y c : ℝ) * h c.1 := by
  rw [configOfWeights_def]
  have hsum : ∀ s : Finset Λ,
      ((∑ c ∈ s, Multiset.replicate (y c) c.1).map h).sum = ∑ c ∈ s, (y c : ℝ) * h c.1 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]
      simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  exact hsum Finset.univ

@[simp]
theorem potential_configOfWeights (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ) :
    potential f p (configOfWeights Λ y) = ∑ c : Λ, (y c : ℝ) * f (dist c.1 p) := by
  rw [potential_def, map_sum_configOfWeights]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [dist_comm]

private theorem count_configOfWeights (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Multiset.count x (configOfWeights Λ y) = ∑ c : Λ, if c.1 = x then y c else 0 := by
  classical
  rw [configOfWeights_def]
  have hsum : ∀ s : Finset Λ,
      Multiset.count x (∑ c ∈ s, Multiset.replicate (y c) c.1) =
        ∑ c ∈ s, if c.1 = x then y c else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha,
        Multiset.count_replicate]
  exact hsum Finset.univ

private theorem sum_ite_val_eq (Λ : Finset (EuclideanSpace ℝ (Fin n))) (y : Λ → ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Λ) :
    (∑ c : Λ, if c.1 = x then y c else 0) = y ⟨x, hx⟩ := by
  classical
  have hcongr : (∑ c : Λ, if c.1 = x then y c else 0) =
      ∑ c : Λ, if ⟨x, hx⟩ = c then y c else 0 :=
    Finset.sum_congr rfl fun c _ ↦ by
      by_cases h : c.1 = x
      · have hc : (⟨x, hx⟩ : Λ) = c := Subtype.ext h.symm
        simp [h, hc]
      · have hc : (⟨x, hx⟩ : Λ) ≠ c := fun h' ↦ h (congrArg Subtype.val h').symm
        simp [h, hc]
  rw [hcongr, Finset.sum_ite_eq]
  simp

/-- Every multiset configuration $C \in \multibinom{\Lambda}{N}$ is represented by an integer
weight vector $y : \Lambda \to \mathbb{N}$ summing to $N$. -/
theorem exists_weights_of_mem_multisetConfig {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ multisetConfig (Λ : Set (EuclideanSpace ℝ (Fin n))) N) :
    ∃ y : Λ → ℕ, (∑ c : Λ, y c = N) ∧ configOfWeights Λ y = C := by
  classical
  obtain ⟨hCcard, hCmem⟩ := mem_multisetConfig.1 hC
  let y : Λ → ℕ := fun c ↦ Multiset.count c.1 C
  have hcfg : configOfWeights Λ y = C := by
    ext x
    rw [count_configOfWeights]
    by_cases hx : x ∈ Λ
    · exact sum_ite_val_eq Λ y hx
    · rw [Finset.sum_eq_zero fun c _ ↦ by simp [show c.1 ≠ x from fun h ↦ hx (h ▸ c.2)]]
      exact (Multiset.count_eq_zero.2 fun hxC ↦ hx (hCmem x hxC)).symm
  exact ⟨y, by rw [← card_configOfWeights, hcfg, hCcard], hcfg⟩

/-- Every subset $S \subseteq \Lambda$ is represented by a binary weight vector
$y : \Lambda \to \{0, 1\}$ summing to $|S|$. -/
theorem exists_binary_weights_of_finset {Λ S : Finset (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ Λ) :
    ∃ y : Λ → ℕ, (∀ c : Λ, y c ≤ 1) ∧ (∑ c : Λ, y c = S.card) ∧
      configOfWeights Λ y = S.val := by
  classical
  let y : Λ → ℕ := fun c ↦ if c.1 ∈ S then 1 else 0
  have hbin : ∀ c : Λ, y c ≤ 1 := fun c ↦ by dsimp [y]; split_ifs <;> omega
  have hcfg : configOfWeights Λ y = S.val := by
    ext x
    rw [count_configOfWeights]
    by_cases hxS : x ∈ S
    · rw [sum_ite_val_eq Λ y (hS hxS)]
      simp [y, hxS, S.nodup]
    · rw [Finset.sum_eq_zero fun c _ ↦ by
        split_ifs with hcx
        · subst hcx; simp [y, hxS]
        · rfl]
      exact (Multiset.count_eq_zero.2 hxS).symm
  exact ⟨y, hbin, by rw [← card_configOfWeights, hcfg, Finset.card_def], hcfg⟩

/-- Whenever $\Lambda$ is nonempty or $N = 0$, there exists an integer weight vector
$y : \Lambda \to \mathbb{N}$ with $\sum_{c \in \Lambda} y_c = N$. -/
theorem exists_weights_sum_eq {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : Λ.Nonempty ∨ N = 0) :
    ∃ y : Λ → ℕ, ∑ c : Λ, y c = N := by
  classical
  rcases hΛ with ⟨c₀, hc₀⟩ | rfl
  · exact ⟨fun c ↦ if c = ⟨c₀, hc₀⟩ then N else 0, by simp⟩
  · exact ⟨fun _ ↦ 0, by simp⟩

/-- Whenever $N \le |\Lambda|$, there exists a binary weight vector $y : \Lambda \to \{0, 1\}$
with $\sum_{c \in \Lambda} y_c = N$. -/
theorem exists_binary_weights_sum_eq {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hN : N ≤ Λ.card) :
    ∃ y : Λ → ℕ, (∀ c : Λ, y c ≤ 1) ∧ ∑ c : Λ, y c = N := by
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hN
  obtain ⟨y, hbin, hsum, _⟩ := exists_binary_weights_of_finset hS
  exact ⟨y, hbin, hsum.trans hScard⟩

/-- The set of integer weight vectors $y : \Lambda \to \mathbb{N}$ with total weight $N$ is
finite. -/
theorem finite_weights_sum_eq (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    {y : Λ → ℕ | ∑ c : Λ, y c = N}.Finite := by
  have hsub : {y : Λ → ℕ | ∑ c : Λ, y c = N} ⊆ Set.pi Set.univ fun _ : Λ ↦ Set.Iic N := by
    intro y hy c _
    rw [Set.mem_Iic, ← hy]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  exact (Set.Finite.pi fun _ ↦ Set.finite_le_nat N).subset hsub

end WeightBridge

section MIPDefinitions

/-- Feasible pairs $(x, y)$ for the lower-bound mixed-integer program on finite samples
$\Lambda, \Gamma$ with control family $g$ and mesh parameter $\varepsilon_\Gamma$. -/
def mipLowerFeasible (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∑ c : Λ, q.2 c = N) ∧
    ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ)}

@[simp, grind =]
theorem mem_mipLowerFeasible {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΓ : ℝ} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipLowerFeasible f g Λ Γ εΓ N ↔ (∑ c : Λ, q.2 c = N) ∧
      ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ) := Iff.rfl

/-- Optimal value of the lower-bound mixed-integer program. -/
noncomputable def mipLowerVal (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipLowerFeasible f g Λ Γ εΓ N)

theorem mipLowerVal_def (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) :
    mipLowerVal f g Λ Γ εΓ N = sSup (Prod.fst '' mipLowerFeasible f g Λ Γ εΓ N) := by
  rfl

/-- Feasible pairs $(x, y)$ for the intermediate lower-bound semi-infinite program restricting
configurations to $\Lambda$ while enforcing constraints for all $p \in A$. -/
def mipLowerInterFeasible (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∑ c : Λ, q.2 c = N) ∧ ∀ p ∈ A, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * f (dist c.1 p)}

@[simp, grind =]
theorem mem_mipLowerInterFeasible {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipLowerInterFeasible f A Λ N ↔
      (∑ c : Λ, q.2 c = N) ∧ ∀ p ∈ A, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * f (dist c.1 p) := Iff.rfl

/-- Optimal value of the intermediate lower-bound program. -/
noncomputable def mipLowerInterVal (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipLowerInterFeasible f A Λ N)

theorem mipLowerInterVal_def (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    mipLowerInterVal f A Λ N = sSup (Prod.fst '' mipLowerInterFeasible f A Λ N) := by
  rfl

/-- Feasible pairs $(x, C)$ for the intermediate upper-bound relaxation retaining all
$C \in \multibinom{\mathrm{conv}(A)}{N}$ while restricting constraints to $p \in \Gamma$. -/
def mipUpperInterFeasible (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    Set (ℝ × Multiset (EuclideanSpace ℝ (Fin n))) :=
  {q | q.2 ∈ multisetConfig (convexHull ℝ A) N ∧ ∀ p ∈ Γ, q.1 ≤ potential f p q.2}

@[simp, grind =]
theorem mem_mipUpperInterFeasible {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {q : ℝ × Multiset (EuclideanSpace ℝ (Fin n))} :
    q ∈ mipUpperInterFeasible f A Γ N ↔
      q.2 ∈ multisetConfig (convexHull ℝ A) N ∧ ∀ p ∈ Γ, q.1 ≤ potential f p q.2 := Iff.rfl

/-- Optimal value of the intermediate upper-bound program. -/
noncomputable def mipUpperInterVal (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipUpperInterFeasible f A Γ N)

theorem mipUpperInterVal_def (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Γ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    mipUpperInterVal f A Γ N = sSup (Prod.fst '' mipUpperInterFeasible f A Γ N) := by
  rfl

/-- Feasible pairs $(x, y)$ for the upper-bound mixed-integer program on finite samples
$\Lambda, \Gamma$ with control family $g$ and mesh parameter $\varepsilon_\Lambda$. -/
def mipUpperFeasible (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∑ c : Λ, q.2 c = N) ∧
    ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ)}

@[simp, grind =]
theorem mem_mipUpperFeasible {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΛ : ℝ} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipUpperFeasible f g Λ Γ εΛ N ↔ (∑ c : Λ, q.2 c = N) ∧
      ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ) := Iff.rfl

/-- Optimal value of the upper-bound mixed-integer program. -/
noncomputable def mipUpperVal (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipUpperFeasible f g Λ Γ εΛ N)

theorem mipUpperVal_def (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) :
    mipUpperVal f g Λ Γ εΛ N = sSup (Prod.fst '' mipUpperFeasible f g Λ Γ εΛ N) := by
  rfl

/-- Binary-variable feasible set ($y \in \{0, 1\}^\Lambda$) for the lower-bound MIP. -/
def mipLowerBinaryFeasible (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
    ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ)}

@[simp, grind =]
theorem mem_mipLowerBinaryFeasible {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΓ : ℝ} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipLowerBinaryFeasible f g Λ Γ εΓ N ↔ (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
      ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ) := Iff.rfl

/-- Optimal value of the binary-variable lower-bound MIP. -/
noncomputable def mipLowerBinaryVal (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipLowerBinaryFeasible f g Λ Γ εΓ N)

theorem mipLowerBinaryVal_def (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΓ : ℝ) (N : ℕ) :
    mipLowerBinaryVal f g Λ Γ εΓ N =
      sSup (Prod.fst '' mipLowerBinaryFeasible f g Λ Γ εΓ N) := by
  rfl

/-- Binary-variable feasible set ($y \in \{0, 1\}^\Lambda$) for the intermediate lower-bound
program. -/
def mipLowerInterBinaryFeasible (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
    ∀ p ∈ A, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * f (dist c.1 p)}

@[simp, grind =]
theorem mem_mipLowerInterBinaryFeasible {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipLowerInterBinaryFeasible f A Λ N ↔ (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
      ∀ p ∈ A, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * f (dist c.1 p) := Iff.rfl

/-- Optimal value of the binary-variable intermediate lower-bound program. -/
noncomputable def mipLowerInterBinaryVal (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipLowerInterBinaryFeasible f A Λ N)

theorem mipLowerInterBinaryVal_def (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    mipLowerInterBinaryVal f A Λ N =
      sSup (Prod.fst '' mipLowerInterBinaryFeasible f A Λ N) := by
  rfl

/-- Binary-variable feasible set ($y \in \{0, 1\}^\Lambda$) for the upper-bound MIP. -/
def mipUpperBinaryFeasible (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) : Set (ℝ × (Λ → ℕ)) :=
  {q | (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
    ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ)}

@[simp, grind =]
theorem mem_mipUpperBinaryFeasible {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΛ : ℝ} {N : ℕ} {q : ℝ × (Λ → ℕ)} :
    q ∈ mipUpperBinaryFeasible f g Λ Γ εΛ N ↔ (∀ c : Λ, q.2 c ≤ 1) ∧ (∑ c : Λ, q.2 c = N) ∧
      ∀ p ∈ Γ, q.1 ≤ ∑ c : Λ, (q.2 c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ) := Iff.rfl

/-- Optimal value of the binary-variable upper-bound MIP. -/
noncomputable def mipUpperBinaryVal (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) : ℝ :=
  sSup (Prod.fst '' mipUpperBinaryFeasible f g Λ Γ εΛ N)

theorem mipUpperBinaryVal_def (f : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Λ Γ : Finset (EuclideanSpace ℝ (Fin n))) (εΛ : ℝ) (N : ℕ) :
    mipUpperBinaryVal f g Λ Γ εΛ N =
      sSup (Prod.fst '' mipUpperBinaryFeasible f g Λ Γ εΛ N) := by
  rfl

end MIPDefinitions

section DiscretizationLemmas

/-- Constraint discretization for lower bounds: if $(x, y)$ satisfies the control-tightened
constraints over an $\varepsilon$-net $\Gamma$ of $A$, then it satisfies the original potential
constraints over all of $A$. -/
theorem lemma_lower_bound {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    (hΓ : IsEpsNet A ε Γ) (y : Λ → ℕ) (x : ℝ)
    (hx : ∀ p ∈ Γ, x ≤ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) - g c.1 p ε)) :
    ∀ p ∈ A, x ≤ ∑ c : Λ, (y c : ℝ) * f (dist c.1 p) := by
  intro p hpA
  obtain ⟨p', hp'Γ, hdist⟩ := hΓ.2 p hpA
  have hp'A : p' ∈ A := hΓ.1 hp'Γ
  refine (hx p' hp'Γ).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  have hcK : c.1 ∈ convexHull ℝ A := hΛ c.2
  have hctrl := hg.dist_right_le hcK hp'A hpA
  have hdp : dist p' p ≤ ε := by rw [dist_comm]; exact hdist.le
  have hmono := (hg.monotoneOn hcK hp'A) (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr hε.le) hdp
  have hdiff : f (dist c.1 p') - f (dist c.1 p) ≤ g c.1 p' ε :=
    (le_abs_self _).trans (hctrl.trans hmono)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (y c))

/-- Multiset phrasing of `lemma_lower_bound` for configurations $C \in \multibinom{\Lambda}{N}$.
-/
theorem lemma_lower_bound_multiset {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : (Λ : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ A)
    (hΓ : IsEpsNet A ε Γ) {N : ℕ} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ multisetConfig (Λ : Set (EuclideanSpace ℝ (Fin n))) N) (x : ℝ)
    (hx : ∀ p ∈ Γ, x ≤ (C.map fun c ↦ f (dist c p) - g c p ε).sum) :
    ∀ p ∈ A, x ≤ potential f p C := by
  obtain ⟨y, _, rfl⟩ := exists_weights_of_mem_multisetConfig hC
  have hx' : ∀ p ∈ Γ, x ≤ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) - g c.1 p ε) := fun p hp ↦ by
    have h := hx p hp
    rwa [map_sum_configOfWeights] at h
  intro p hp
  rw [potential_configOfWeights]
  exact lemma_lower_bound hg hε hΛ hΓ y x hx' p hp

/-- Configuration discretization for upper bounds: any $C \in \multibinom{\mathrm{conv}(A)}{N}$
satisfying $x \le U_f(p, C)$ for all $p \in \Gamma \subseteq A$ can be snapped onto an
$\varepsilon$-net $\Lambda$ of $\mathrm{conv}(A)$ while satisfying the control-relaxed constraints
on $\Gamma$. -/
theorem lemma_upper_bound {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsEpsNet (convexHull ℝ A) ε Λ)
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A)
    {N : ℕ} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ multisetConfig (convexHull ℝ A) N) (x : ℝ)
    (hx : ∀ p ∈ Γ, x ≤ potential f p C) :
    ∃ C' ∈ multisetConfig (Λ : Set (EuclideanSpace ℝ (Fin n))) N,
      ∀ p ∈ Γ, x ≤ (C'.map fun c ↦ f (dist c p) + g c p ε).sum := by
  obtain ⟨hCcard, hCK⟩ := mem_multisetConfig.1 hC
  subst hCcard
  obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
  have hωK : ∀ i : Fin C.card, ω i ∈ convexHull ℝ A := fun i ↦
    hCK (ω i) (hω ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
  choose ω' hω'Λ hω'dist using fun i : Fin C.card ↦ hΛ.2 (ω i) (hωK i)
  refine ⟨multisetOfFn ω', multisetOfFn_mem_multisetConfig hω'Λ, fun p hpΓ ↦ ?_⟩
  have hpA : p ∈ A := hΓ hpΓ
  have hxp : x ≤ ∑ i : Fin C.card, f (dist (ω i) p) := by
    have h1 := hx p hpΓ
    rw [← hω, potential_ofFn] at h1
    simpa only [dist_comm p] using h1
  have hmap : ((multisetOfFn ω').map fun c ↦ f (dist c p) + g c p ε).sum =
      ∑ i : Fin C.card, (f (dist (ω' i) p) + g (ω' i) p ε) := by
    rw [multisetOfFn_eq_map_univ, Multiset.map_map]; rfl
  rw [hmap]
  refine hxp.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hc'K : ω' i ∈ convexHull ℝ A := hΛ.1 (hω'Λ i)
  have hctrl := hg.dist_left_le hc'K (hωK i) hpA
  have hdist : dist (ω' i) (ω i) ≤ ε := by rw [dist_comm]; exact (hω'dist i).le
  have hmono := (hg.monotoneOn hc'K hpA) (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr hε.le) hdist
  have hdiff : -(f (dist (ω' i) p) - f (dist (ω i) p)) ≤ g (ω' i) p ε :=
    (neg_le_abs _).trans (hctrl.trans hmono)
  linarith

/-- Weight-vector phrasing of `lemma_upper_bound`. -/
theorem lemma_upper_bound_weights {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsEpsNet (convexHull ℝ A) ε Λ)
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A)
    {N : ℕ} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ multisetConfig (convexHull ℝ A) N) (x : ℝ)
    (hx : ∀ p ∈ Γ, x ≤ potential f p C) :
    ∃ y : Λ → ℕ, (∑ c : Λ, y c = N) ∧
      ∀ p ∈ Γ, x ≤ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) + g c.1 p ε) := by
  obtain ⟨C', hC'mem, hC'bound⟩ := lemma_upper_bound hg hε hΛ hΓ hC x hx
  obtain ⟨y, hy_sum, rfl⟩ := exists_weights_of_mem_multisetConfig hC'mem
  refine ⟨y, hy_sum, fun p hp ↦ ?_⟩
  have h := hC'bound p hp
  rwa [map_sum_configOfWeights] at h

end DiscretizationLemmas

section Attainment

private theorem isGreatest_fst_of_finite_weights {Λ : Finset (EuclideanSpace ℝ (Fin n))}
    {S : Set (Λ → ℕ)} (hSfin : S.Finite) (hSne : S.Nonempty)
    (Φ : (Λ → ℕ) → ℝ) {F : Set (ℝ × (Λ → ℕ))}
    (hF : ∀ q, q ∈ F ↔ q.2 ∈ S ∧ q.1 ≤ Φ q.2) :
    IsGreatest (Prod.fst '' F) (sSup (Prod.fst '' F)) := by
  have hfin_ne : hSfin.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := hSne
    exact ⟨y, hSfin.mem_toFinset.2 hy⟩
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hSfin.toFinset.exists_max_image Φ hfin_ne
  have hmax : IsGreatest (Prod.fst '' F) (Φ y₀) := by
    refine ⟨⟨(Φ y₀, y₀), (hF _).2 ⟨hSfin.mem_toFinset.1 hy₀_mem, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hyS, hxyΦ⟩ := (hF _).1 hxy
    exact hxyΦ.trans (hy₀_max y (hSfin.mem_toFinset.2 hyS))
  rwa [hmax.csSup_eq]

private theorem continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) {φ : β → α → ℝ} (hφ : ∀ b ∈ s, Continuous (φ b)) :
    Continuous (fun a ↦ s.inf' hs fun b ↦ φ b a) := by
  classical
  refine Finset.Nonempty.cons_induction (fun b ↦ ?_) (fun b t hbt ht ih ↦ ?_) hs hφ
  · intro hφ
    simpa using hφ b (Finset.mem_singleton_self b)
  · intro hφ
    have hcont_b : Continuous (φ b) := hφ b (Finset.mem_cons_self b t)
    have hcont_t : Continuous (fun a ↦ t.inf' ht fun c ↦ φ c a) :=
      ih fun c hc ↦ hφ c (Finset.mem_cons_of_mem hc)
    have heq : (fun a ↦ (Finset.cons b t hbt).inf' (Finset.cons_nonempty hbt) fun c ↦ φ c a) =
        fun a ↦ min (φ b a) (t.inf' ht fun c ↦ φ c a) := by
      ext a
      exact Finset.inf'_cons ht _
    rw [heq]
    exact hcont_b.min hcont_t

/-- Attainment of the optimal value for the lower-bound MIP. -/
theorem isGreatest_mipLower {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΓ : ℝ} {N : ℕ}
    (hΛ : Λ.Nonempty ∨ N = 0) (hΓ : Γ.Nonempty) :
    IsGreatest (Prod.fst '' mipLowerFeasible f g Λ Γ εΓ N) (mipLowerVal f g Λ Γ εΓ N) := by
  rw [mipLowerVal_def]
  refine isGreatest_fst_of_finite_weights (finite_weights_sum_eq Λ N)
    (exists_weights_sum_eq hΛ)
    (fun y ↦ Γ.inf' hΓ fun p ↦ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ)) fun q ↦ ?_
  simp only [mem_mipLowerFeasible, Set.mem_ofPred_eq, Finset.le_inf'_iff]

/-- Attainment of the optimal value for the intermediate lower-bound program. -/
theorem isGreatest_mipLowerInter {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty)
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ} (hΛ : Λ.Nonempty ∨ N = 0) :
    IsGreatest (Prod.fst '' mipLowerInterFeasible f A Λ N) (mipLowerInterVal f A Λ N) := by
  rw [mipLowerInterVal_def]
  refine isGreatest_fst_of_finite_weights (finite_weights_sum_eq Λ N)
    (exists_weights_sum_eq hΛ) (fun y ↦ polarization f A (configOfWeights Λ y)) fun q ↦ ?_
  simp only [mem_mipLowerInterFeasible, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ le_polarization hAne fun p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [potential_configOfWeights]; exact h p hp
  · rw [← potential_configOfWeights]
    exact h.trans (polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hp _)

/-- Attainment of the optimal value for the intermediate upper-bound program. -/
theorem isGreatest_mipUpperInter {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {Γ : Finset (EuclideanSpace ℝ (Fin n))} (hΓ : Γ.Nonempty) (N : ℕ) :
    IsGreatest (Prod.fst '' mipUpperInterFeasible f A Γ N) (mipUpperInterVal f A Γ N) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ A
  have hKne : K.Nonempty := hAne.mono (subset_convexHull ℝ A)
  let S : Set (Fin N → EuclideanSpace ℝ (Fin n)) := Set.pi Set.univ fun _ ↦ K
  have hSne : S.Nonempty := ⟨fun _ ↦ hKne.some, fun _ _ ↦ hKne.some_mem⟩
  have hScpt : IsCompact S := isCompact_univ_pi fun _ ↦ hAcpt.convexHull
  let φ : EuclideanSpace ℝ (Fin n) → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ω ↦ potential f p (multisetOfFn ω)
  have hφcont : ∀ p ∈ Γ, Continuous (φ p) := fun p _ ↦ by
    change Continuous (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦
      potential f p (multisetOfFn ω))
    simp_rw [potential_ofFn]
    have hsum : ∀ s : Finset (Fin N),
        Continuous (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, f (dist p (ω i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        exact (hf.continuousOn.comp_continuous (continuous_const.dist (continuous_apply i))
          fun _ ↦ mem_Ici.mpr dist_nonneg).add ih
    exact hsum Finset.univ
  let Φ : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun ω ↦ Γ.inf' hΓ fun p ↦ φ p ω
  have hΦcont : Continuous Φ := continuous_finset_inf' hΓ hφcont
  obtain ⟨ω₀, hω₀S, hω₀max⟩ := hScpt.exists_isMaxOn hSne hΦcont.continuousOn
  let C₀ := multisetOfFn ω₀
  have hC₀_mem : C₀ ∈ multisetConfig K N := multisetOfFn_mem_multisetConfig fun i ↦ hω₀S i trivial
  have hmax : IsGreatest (Prod.fst '' mipUpperInterFeasible f A Γ N) (Φ ω₀) := by
    refine ⟨⟨(Φ ω₀, C₀), ⟨hC₀_mem, fun p hp ↦ ?_⟩, rfl⟩, ?_⟩
    · exact Finset.inf'_le (f := fun q ↦ potential f q C₀) hp
    · rintro _ ⟨⟨x, C⟩, ⟨hC_mem, hx⟩, rfl⟩
      obtain ⟨hCcard, hCK⟩ := mem_multisetConfig.1 hC_mem
      subst hCcard
      obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
      have hωS : ω ∈ S := fun i _ ↦ hCK (ω i) (hω ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
      have hxΦ : x ≤ Φ ω := (Finset.le_inf'_iff hΓ _).2 fun p hp ↦ by
        simpa only [φ, hω] using hx p hp
      exact hxΦ.trans (hω₀max hωS)
  rw [mipUpperInterVal_def, hmax.csSup_eq]
  exact hmax

/-- Attainment of the optimal value for the upper-bound MIP. -/
theorem isGreatest_mipUpper {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΛ : ℝ} {N : ℕ}
    (hΛ : Λ.Nonempty ∨ N = 0) (hΓ : Γ.Nonempty) :
    IsGreatest (Prod.fst '' mipUpperFeasible f g Λ Γ εΛ N) (mipUpperVal f g Λ Γ εΛ N) := by
  rw [mipUpperVal_def]
  refine isGreatest_fst_of_finite_weights (finite_weights_sum_eq Λ N)
    (exists_weights_sum_eq hΛ)
    (fun y ↦ Γ.inf' hΓ fun p ↦ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ)) fun q ↦ ?_
  simp only [mem_mipUpperFeasible, Set.mem_ofPred_eq, Finset.le_inf'_iff]

private theorem finite_binary_weights_sum_eq (Λ : Finset (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    {y : Λ → ℕ | (∀ c : Λ, y c ≤ 1) ∧ ∑ c : Λ, y c = N}.Finite :=
  (finite_weights_sum_eq Λ N).subset fun _ hy ↦ hy.2

/-- Attainment of the optimal value for the binary-variable lower-bound MIP. -/
theorem isGreatest_mipLowerBinary {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΓ : ℝ} {N : ℕ}
    (hN : N ≤ Λ.card) (hΓ : Γ.Nonempty) :
    IsGreatest (Prod.fst '' mipLowerBinaryFeasible f g Λ Γ εΓ N)
      (mipLowerBinaryVal f g Λ Γ εΓ N) := by
  rw [mipLowerBinaryVal_def]
  refine isGreatest_fst_of_finite_weights (finite_binary_weights_sum_eq Λ N)
    (exists_binary_weights_sum_eq hN)
    (fun y ↦ Γ.inf' hΓ fun p ↦ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) - g c.1 p εΓ)) fun q ↦ ?_
  simp only [mem_mipLowerBinaryFeasible, Set.mem_ofPred_eq, Finset.le_inf'_iff, and_assoc]

/-- Attainment of the optimal value for the binary-variable intermediate lower-bound program. -/
theorem isGreatest_mipLowerInterBinary {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty)
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ} (hN : N ≤ Λ.card) :
    IsGreatest (Prod.fst '' mipLowerInterBinaryFeasible f A Λ N)
      (mipLowerInterBinaryVal f A Λ N) := by
  rw [mipLowerInterBinaryVal_def]
  refine isGreatest_fst_of_finite_weights (finite_binary_weights_sum_eq Λ N)
    (exists_binary_weights_sum_eq hN) (fun y ↦ polarization f A (configOfWeights Λ y)) fun q ↦ ?_
  simp only [mem_mipLowerInterBinaryFeasible, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ le_polarization hAne fun p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [potential_configOfWeights]; exact h p hp
  · rw [← potential_configOfWeights]
    exact h.trans (polarization_le_potential (fun _ ht ↦ hf.nonneg ht) hp _)

/-- Attainment of the optimal value for the binary-variable upper-bound MIP. -/
theorem isGreatest_mipUpperBinary {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΛ : ℝ} {N : ℕ}
    (hN : N ≤ Λ.card) (hΓ : Γ.Nonempty) :
    IsGreatest (Prod.fst '' mipUpperBinaryFeasible f g Λ Γ εΛ N)
      (mipUpperBinaryVal f g Λ Γ εΛ N) := by
  rw [mipUpperBinaryVal_def]
  refine isGreatest_fst_of_finite_weights (finite_binary_weights_sum_eq Λ N)
    (exists_binary_weights_sum_eq hN)
    (fun y ↦ Γ.inf' hΓ fun p ↦ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) + g c.1 p εΛ)) fun q ↦ ?_
  simp only [mem_mipUpperBinaryFeasible, Set.mem_ofPred_eq, Finset.le_inf'_iff, and_assoc]

end Attainment

section HierarchyAndBinary

/-- Main bounding hierarchy: for $\varepsilon_\Lambda$-net $\Lambda$ of $\mathrm{conv}(A)$,
$\varepsilon_\Gamma$-net $\Gamma$ of $A$, and control family $g$, the maximal polarization
$\mathcal{P}_f(A)$ is bracketed by the four mixed-integer and semi-infinite programs. -/
theorem mip_hierarchy {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {εΛ εΓ : ℝ} (hεΛ : 0 < εΛ) (hεΓ : 0 < εΓ)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsEpsNet (convexHull ℝ A) εΛ Λ) (hΓ : IsEpsNet A εΓ Γ) (N : ℕ) :
    mipLowerVal f g Λ Γ εΓ N ≤ mipLowerInterVal f A Λ N ∧
      mipLowerInterVal f A Λ N ≤ maxPolarization f A N ∧
      maxPolarization f A N ≤ mipUpperInterVal f A Γ N ∧
      mipUpperInterVal f A Γ N ≤ mipUpperVal f g Λ Γ εΛ N := by
  have hΛne : Λ.Nonempty := hΛ.nonempty (hAne.mono (subset_convexHull ℝ A))
  have hΓne : Γ.Nonempty := hΓ.nonempty hAne
  have h1 : mipLowerVal f g Λ Γ εΓ N ≤ mipLowerInterVal f A Λ N := by
    obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLower (Or.inl hΛne) hΓne).1
    rw [← hx]
    have hfeas : (x, y) ∈ mipLowerInterFeasible f A Λ N :=
      ⟨hxy.1, lemma_lower_bound hg hεΓ hΛ.1 hΓ y x hxy.2⟩
    exact (isGreatest_mipLowerInter hf hAne (Or.inl hΛne)).2 (mem_image_of_mem _ hfeas)
  have h2 : mipLowerInterVal f A Λ N ≤ maxPolarization f A N := by
    obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLowerInter hf hAne (Or.inl hΛne)).1
    rw [← hx]
    have hmemΛ := mem_multisetConfig.1 (configOfWeights_mem_multisetConfig hxy.1)
    have hfeas : (x, configOfWeights Λ y) ∈ sipFeasible f A N := mem_sipFeasible.2
      ⟨mem_multisetConfig.2 ⟨hmemΛ.1, fun c hc ↦ hΛ.1 (hmemΛ.2 c hc)⟩,
        fun p hp ↦ by rw [potential_configOfWeights]; exact hxy.2 p hp⟩
    exact (isGreatest_sip hf hAne hAcpt N).2 (mem_image_of_mem _ hfeas)
  have h3 : maxPolarization f A N ≤ mipUpperInterVal f A Γ N := by
    obtain ⟨⟨x, C⟩, hC, hx⟩ := (isGreatest_sip hf hAne hAcpt N).1
    rw [← hx]
    have hC' := mem_sipFeasible.1 hC
    have hfeas : (x, C) ∈ mipUpperInterFeasible f A Γ N := ⟨hC'.1, fun p hp ↦ hC'.2 p (hΓ.1 hp)⟩
    exact (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).2 (mem_image_of_mem _ hfeas)
  have h4 : mipUpperInterVal f A Γ N ≤ mipUpperVal f g Λ Γ εΛ N := by
    obtain ⟨⟨x, C⟩, hC, hx⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
    rw [← hx]
    obtain ⟨y, hy_sum, hy_bound⟩ := lemma_upper_bound_weights hg hεΛ hΛ hΓ.1 hC.1 x hC.2
    have hfeas : (x, y) ∈ mipUpperFeasible f g Λ Γ εΛ N := ⟨hy_sum, hy_bound⟩
    exact (isGreatest_mipUpper (Or.inl hΛne) hΓne).2 (mem_image_of_mem _ hfeas)
  exact ⟨h1, h2, h3, h4⟩

/-- Binary lower-bound remark: restricting the integer weights $y \in \{0, \dots, N\}^\Lambda$
to binary weights $y \in \{0, 1\}^\Lambda$ still yields a valid lower bound on `mipLowerVal`. -/
theorem mipLowerBinaryVal_le_mipLowerVal {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {εΓ : ℝ} {N : ℕ}
    (hN : N ≤ Λ.card) (hΓ : Γ.Nonempty) :
    mipLowerBinaryVal f g Λ Γ εΓ N ≤ mipLowerVal f g Λ Γ εΓ N := by
  have hΛ : Λ.Nonempty ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact Or.inr rfl
    · exact Or.inl (Finset.card_pos.1 (lt_of_lt_of_le hNpos hN))
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := (isGreatest_mipLowerBinary hN hΓ).1
  rw [← hx]
  have hfeas : (x, y) ∈ mipLowerFeasible f g Λ Γ εΓ N := ⟨hxy.2.1, hxy.2.2⟩
  exact (isGreatest_mipLower hΛ hΓ).2 (mem_image_of_mem _ hfeas)

/-- An $(\varepsilon, k)$-net of a nonempty set $S$ contains at least $k$ points. -/
theorem IsOrderEpsNet.le_card {S : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} {k : ℕ}
    {Λ : Finset (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty) (hΛ : IsOrderEpsNet S ε k Λ) :
    k ≤ Λ.card := by
  obtain ⟨p, hp⟩ := hS
  exact ((isOrderEpsNet_iff.1 hΛ).2 p hp).trans (Finset.card_filter_le _ _)

private theorem exists_inj_near_of_isOrderEpsNet {S : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {N : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin n))} (hΛ : IsOrderEpsNet S ε N Λ)
    (ω : Fin N → EuclideanSpace ℝ (Fin n)) (hω : ∀ i, ω i ∈ S) :
    ∃ ω' : Fin N → EuclideanSpace ℝ (Fin n),
      Function.Injective ω' ∧ ∀ i, ω' i ∈ Λ ∧ dist (ω' i) (ω i) < ε := by
  classical
  have hrec : ∀ k (hk : k ≤ N),
      ∃ φ : Fin k → EuclideanSpace ℝ (Fin n),
        Function.Injective φ ∧
        ∀ i : Fin k, φ i ∈ Λ ∧ dist (φ i) (ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩) < ε := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφinj, hφprop⟩ := ih (Nat.le_of_succ_le hk)
      let used : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image φ
      let B : Finset (EuclideanSpace ℝ (Fin n)) := Λ.filter fun c ↦ dist c (ω ⟨k, hk⟩) < ε
      have hBcard : N ≤ B.card := (isOrderEpsNet_iff.1 hΛ).2 (ω ⟨k, hk⟩) (hω ⟨k, hk⟩)
      have hused_card : used.card ≤ k :=
        (Finset.card_image_le (s := Finset.univ) (f := φ)).trans (by simp)
      have hnot_sub : ¬ B ⊆ used := fun hsub ↦ by
        have hle := hBcard.trans ((Finset.card_le_card hsub).trans hused_card)
        omega
      obtain ⟨z, hzB, hznot⟩ := Finset.not_subset.1 hnot_sub
      obtain ⟨hzΛ, hzdist⟩ := Finset.mem_filter.1 hzB
      let φ' : Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ if hi : i.1 < k then φ ⟨i.1, hi⟩ else z
      refine ⟨φ', ?_, ?_⟩
      · intro i j hij
        dsimp only [φ'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hφinj hij))
        · exact False.elim (hznot (Finset.mem_image.2 ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
        · exact False.elim (hznot (Finset.mem_image.2 ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · exact Fin.ext (by omega)
      · intro i
        dsimp only [φ']
        split_ifs with hi
        · exact hφprop ⟨i.1, hi⟩
        · have hiLt : i.1 < k + 1 := i.isLt
          have hfin : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin N) = ⟨k, hk⟩ :=
            Fin.ext (show i.1 = k by omega)
          rw [hfin]
          exact ⟨hzΛ, hzdist⟩
  exact hrec N le_rfl

/-- Greedy distinct-point discretization: given an $(\varepsilon, N)$-net $\Lambda$ of
$\mathrm{conv}(A)$, any configuration $C \in \multibinom{\mathrm{conv}(A)}{N}$ feasible for
$\Gamma \subseteq A$ can be snapped to $N$ distinct points of $\Lambda$ (binary weights
$y \in \{0, 1\}^\Lambda$) satisfying the control-relaxed upper-bound constraints. -/
theorem lemma_upper_bound_binary {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {ε : ℝ} (hε : 0 < ε)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : IsOrderEpsNet (convexHull ℝ A) ε N Λ)
    (hΓ : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A)
    {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ multisetConfig (convexHull ℝ A) N) (x : ℝ)
    (hx : ∀ p ∈ Γ, x ≤ potential f p C) :
    ∃ y : Λ → ℕ, (∀ c : Λ, y c ≤ 1) ∧ (∑ c : Λ, y c = N) ∧
      ∀ p ∈ Γ, x ≤ ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) + g c.1 p ε) := by
  classical
  obtain ⟨hCcard, hCK⟩ := mem_multisetConfig.1 hC
  subst hCcard
  obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
  have hωK : ∀ i : Fin C.card, ω i ∈ convexHull ℝ A := fun i ↦
    hCK (ω i) (hω ▸ mem_multisetOfFn.2 ⟨i, rfl⟩)
  obtain ⟨ω', hω'inj, hω'prop⟩ := exists_inj_near_of_isOrderEpsNet hΛ ω hωK
  let S : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image ω'
  have hSsub : S ⊆ Λ := fun c hc ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    exact (hω'prop i).1
  have hScard : S.card = C.card := by
    rw [Finset.card_image_of_injective _ hω'inj, Finset.card_fin]
  have hSval : S.val = multisetOfFn ω' := by
    rw [multisetOfFn_eq_map_univ]
    exact Finset.image_val_of_injOn (hω'inj.injOn)
  obtain ⟨y, hybin, hysum, hycfg⟩ := exists_binary_weights_of_finset hSsub
  refine ⟨y, hybin, hysum.trans hScard, fun p hpΓ ↦ ?_⟩
  have hpA : p ∈ A := hΓ hpΓ
  have hxp : x ≤ ∑ i : Fin C.card, f (dist (ω i) p) := by
    have h1 := hx p hpΓ
    rw [← hω, potential_ofFn] at h1
    simpa only [dist_comm p] using h1
  have hsum_eq : ∑ c : Λ, (y c : ℝ) * (f (dist c.1 p) + g c.1 p ε) =
      ∑ i : Fin C.card, (f (dist (ω' i) p) + g (ω' i) p ε) := by
    rw [← map_sum_configOfWeights Λ y (fun c ↦ f (dist c p) + g c p ε), hycfg, hSval,
      multisetOfFn_eq_map_univ, Multiset.map_map]
    rfl
  rw [hsum_eq]
  refine hxp.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hc'K : ω' i ∈ convexHull ℝ A := (isOrderEpsNet_iff.1 hΛ).1 (hω'prop i).1
  have hctrl := hg.dist_left_le hc'K (hωK i) hpA
  have hmono := (hg.monotoneOn hc'K hpA) (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr hε.le)
    (hω'prop i).2.le
  have hdiff : -(f (dist (ω' i) p) - f (dist (ω i) p)) ≤ g (ω' i) p ε :=
    (neg_le_abs _).trans (hctrl.trans hmono)
  linarith

/-- Binary upper bound: when $\Lambda$ is an $(\varepsilon_\Lambda, N)$-net of
$\mathrm{conv}(A)$ and $\Gamma$ is an $\varepsilon_\Gamma$-net of $A$, the intermediate upper
bound is bounded above by the binary-variable upper-bound MIP. -/
theorem mipUpperInterVal_le_mipUpperBinaryVal {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsControlFamily f A g) {εΛ εΓ : ℝ} (hεΛ : 0 < εΛ)
    {Λ Γ : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hΛ : IsOrderEpsNet (convexHull ℝ A) εΛ N Λ) (hΓ : IsEpsNet A εΓ Γ) :
    mipUpperInterVal f A Γ N ≤ mipUpperBinaryVal f g Λ Γ εΛ N := by
  have hΓne : Γ.Nonempty := hΓ.nonempty hAne
  have hNcard : N ≤ Λ.card := hΛ.le_card (hAne.mono (subset_convexHull ℝ A))
  obtain ⟨⟨x, C⟩, hC, hx⟩ := (isGreatest_mipUpperInter hf hAne hAcpt hΓne N).1
  rw [← hx]
  obtain ⟨y, hybin, hysum, hybound⟩ := lemma_upper_bound_binary hg hεΛ hΛ hΓ.1 hC.1 x hC.2
  have hfeas : (x, y) ∈ mipUpperBinaryFeasible f g Λ Γ εΛ N := ⟨hybin, hysum, hybound⟩
  exact (isGreatest_mipUpperBinary hNcard hΓne).2 (mem_image_of_mem _ hfeas)

end HierarchyAndBinary

end Papers.arxiv_2303_10101
