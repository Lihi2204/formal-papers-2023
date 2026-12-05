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

public import PaperLib.Dynamics.ThermodynamicFormalism.MetricPressure

/-!
# Feldman–Katok Pseudo-Chains and Pseudo-Orbits

Formalization of Section 2.1 of Fangzhou Cai, *Feldman-Katok pseudo-orbits and topological
pressure* (`arXiv:2305.04057`): classical $\alpha$-pseudo-orbits, finite Feldman–Katok
$\alpha$-pseudo-chains of density $1 - \delta$, infinite Feldman–Katok $\alpha$-pseudo-orbits
controlled by a block-bound sequence $N_\delta$, inclusion and alternating-orbit witnesses, and
closedness and shift-invariance of $FKPO_{\alpha,\delta}$ in the product space $X^{\mathbb{N}}$.

## Main declarations

- `Papers.arxiv_2305_04057.IsAlphaPseudoOrbit`,
  `Papers.arxiv_2305_04057.alphaPseudoOrbitSet`: classical $\alpha$-pseudo-orbits.
- `Papers.arxiv_2305_04057.IsFKPseudoChain`: finite $FK$-$\alpha$-pseudo-chains of density
  $1 - \delta$.
- `Papers.arxiv_2305_04057.IsFKPseudoOrbit`,
  `Papers.arxiv_2305_04057.fkPseudoOrbitSet`: infinite $FK$-$\alpha$-pseudo-orbits controlled by
  $N_\delta$.
- `Papers.arxiv_2305_04057.isFKPseudoChain_of_forall_dist_le`,
  `Papers.arxiv_2305_04057.alphaPseudoOrbitSet_subset_fkPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.isFKPseudoOrbit_alternating`,
  `Papers.arxiv_2305_04057.fkPseudoOrbitSet_mono_alpha`: containment, monotonicity, and
  alternating-orbit separation witnesses.
- `Papers.arxiv_2305_04057.oneSidedShift_mem_fkPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.mapsTo_oneSidedShift_fkPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.iterate_oneSidedShift_mem_fkPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.isClosed_fkPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.isCompact_fkPseudoOrbitSet`: shift invariance and compactness of
  $FKPO_{\alpha,\delta}$.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:2305.04057`):
- Classical $\alpha$-pseudo-orbits (`PO_\alpha`): `IsAlphaPseudoOrbit`, `alphaPseudoOrbitSet`.
- Definition 2.1 ($FK$-$\alpha$-pseudo-chain): `IsFKPseudoChain`.
- Remark 2.2: `isFKPseudoChain_of_forall_dist_le`.
- Definition 2.3 ($FK$-$\alpha$-pseudo-orbit `FKPO_{\alpha,\delta}`): `IsFKPseudoOrbit`,
  `fkPseudoOrbitSet`.
- Remark 2.4: `alphaPseudoOrbitSet_subset_fkPseudoOrbitSet`, `isFKPseudoOrbit_alternating`,
  `fkPseudoOrbitSet_mono_alpha`.
- Proposition 2.5: `oneSidedShift_mem_fkPseudoOrbitSet`, `mapsTo_oneSidedShift_fkPseudoOrbitSet`,
  `iterate_oneSidedShift_mem_fkPseudoOrbitSet`, `isClosed_fkPseudoOrbitSet`,
  `isCompact_fkPseudoOrbitSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped Topology

namespace Papers.arxiv_2305_04057

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Classical $\alpha$-pseudo-orbit: a sequence $x \in X^{\mathbb{N}}$ satisfying
$\mathrm{dist}(T(x_i), x_{i+1}) \le \alpha$ for every $i \in \mathbb{N}$. -/
def IsAlphaPseudoOrbit (T : X → X) (α : ℝ) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (T (x i)) (x (i + 1)) ≤ α

/-- Definitional unfolding of `IsAlphaPseudoOrbit`. -/
lemma isAlphaPseudoOrbit_def (T : X → X) (α : ℝ) (x : ℕ → X) :
    IsAlphaPseudoOrbit T α x = ∀ i : ℕ, dist (T (x i)) (x (i + 1)) ≤ α := rfl

/-- Characterization of `IsAlphaPseudoOrbit`. -/
@[simp, grind =]
lemma isAlphaPseudoOrbit_iff {T : X → X} {α : ℝ} {x : ℕ → X} :
    IsAlphaPseudoOrbit T α x ↔ ∀ i : ℕ, dist (T (x i)) (x (i + 1)) ≤ α := Iff.rfl

/-- The set $PO_\alpha(X, T)$ of all $\alpha$-pseudo-orbits in $X^{\mathbb{N}}$. -/
def alphaPseudoOrbitSet (T : X → X) (α : ℝ) : Set (ℕ → X) :=
  {x : ℕ → X | IsAlphaPseudoOrbit T α x}

/-- Definitional unfolding of `alphaPseudoOrbitSet`. -/
lemma alphaPseudoOrbitSet_def (T : X → X) (α : ℝ) :
    alphaPseudoOrbitSet T α = {x : ℕ → X | IsAlphaPseudoOrbit T α x} := rfl

/-- Membership characterization for `alphaPseudoOrbitSet`. -/
@[simp, grind =]
lemma mem_alphaPseudoOrbitSet_iff {T : X → X} {α : ℝ} {x : ℕ → X} :
    x ∈ alphaPseudoOrbitSet T α ↔ IsAlphaPseudoOrbit T α x := Iff.rfl

/-- Finite Feldman–Katok $\alpha$-pseudo-chain of density $1 - \delta$: a word $w \in X^n$
admitting $k > (1 - \delta) n$ and strictly increasing index tuples $i, j : \mathrm{Fin}\, k
\to \mathrm{Fin}\, n$ with $\mathrm{dist}(T^{j_{t+1} - j_t}(w_{i_t}), w_{i_{t+1}}) \le
\alpha$ for all $t + 1 < k$. -/
def IsFKPseudoChain (T : X → X) (α δ : ℝ) (n : ℕ) (w : Fin n → X) : Prop :=
  ∃ (k : ℕ) (i j : Fin k → Fin n),
    (1 - δ) * (n : ℝ) < (k : ℝ) ∧ StrictMono i ∧ StrictMono j ∧
    ∀ (t : ℕ) (ht : t + 1 < k),
      dist (T^[((j ⟨t + 1, ht⟩ : ℕ) - (j ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ))]
        (w (i ⟨t, Nat.lt_of_succ_lt ht⟩))) (w (i ⟨t + 1, ht⟩)) ≤ α

/-- Definitional unfolding of `IsFKPseudoChain`. -/
lemma isFKPseudoChain_def (T : X → X) (α δ : ℝ) (n : ℕ) (w : Fin n → X) :
    IsFKPseudoChain T α δ n w =
      ∃ (k : ℕ) (i j : Fin k → Fin n),
        (1 - δ) * (n : ℝ) < (k : ℝ) ∧ StrictMono i ∧ StrictMono j ∧
        ∀ (t : ℕ) (ht : t + 1 < k),
          dist (T^[((j ⟨t + 1, ht⟩ : ℕ) - (j ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ))]
            (w (i ⟨t, Nat.lt_of_succ_lt ht⟩))) (w (i ⟨t + 1, ht⟩)) ≤ α := rfl

/-- Infinite Feldman–Katok $\alpha$-pseudo-orbit of density $1 - \delta$ controlled by $N_\delta$:
a sequence $x \in X^{\mathbb{N}}$ admitting a strictly increasing cut sequence
$0 \le s_0 < s_1 < \dots$ with $s_0 \le N_\delta$ and $s_{i+1} - s_i \le N_\delta$ such that
every block $(x_{s_n}, \dots, x_{s_m - 1})$ ($n < m$) is a $FK$-$\alpha$-pseudo-chain of density
$1 - \delta$. -/
def IsFKPseudoOrbit (T : X → X) (α δ : ℝ) (Nδ : ℕ) (x : ℕ → X) : Prop :=
  ∃ s : ℕ → ℕ,
    s 0 ≤ Nδ ∧ StrictMono s ∧ (∀ i : ℕ, s (i + 1) - s i ≤ Nδ) ∧
    ∀ n m : ℕ, n < m →
      IsFKPseudoChain T α δ (s m - s n) (fun r : Fin (s m - s n) ↦ x (s n + r.1))

/-- Definitional unfolding of `IsFKPseudoOrbit`. -/
lemma isFKPseudoOrbit_def (T : X → X) (α δ : ℝ) (Nδ : ℕ) (x : ℕ → X) :
    IsFKPseudoOrbit T α δ Nδ x =
      ∃ s : ℕ → ℕ,
        s 0 ≤ Nδ ∧ StrictMono s ∧ (∀ i : ℕ, s (i + 1) - s i ≤ Nδ) ∧
        ∀ n m : ℕ, n < m →
          IsFKPseudoChain T α δ (s m - s n) (fun r : Fin (s m - s n) ↦ x (s n + r.1)) := rfl

/-- The set $FKPO_{\alpha,\delta}(X, T, N_\delta)$ of all Feldman–Katok pseudo-orbits controlled
by $N_\delta$. -/
def fkPseudoOrbitSet (T : X → X) (α δ : ℝ) (Nδ : ℕ) : Set (ℕ → X) :=
  {x : ℕ → X | IsFKPseudoOrbit T α δ Nδ x}

/-- Definitional unfolding of `fkPseudoOrbitSet`. -/
lemma fkPseudoOrbitSet_def (T : X → X) (α δ : ℝ) (Nδ : ℕ) :
    fkPseudoOrbitSet T α δ Nδ = {x : ℕ → X | IsFKPseudoOrbit T α δ Nδ x} := rfl

/-- Membership characterization for `fkPseudoOrbitSet`. -/
@[simp, grind =]
lemma mem_fkPseudoOrbitSet_iff {T : X → X} {α δ : ℝ} {Nδ : ℕ} {x : ℕ → X} :
    x ∈ fkPseudoOrbitSet T α δ Nδ ↔ IsFKPseudoOrbit T α δ Nδ x := Iff.rfl

end Definitions

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X]

private lemma isFKPseudoChain_congr {T : X → X} {α δ : ℝ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {w₁ : Fin n₁ → X} {w₂ : Fin n₂ → X}
    (hw : ∀ (r : ℕ) (hr₁ : r < n₁) (hr₂ : r < n₂), w₁ ⟨r, hr₁⟩ = w₂ ⟨r, hr₂⟩) :
    IsFKPseudoChain T α δ n₁ w₁ ↔ IsFKPseudoChain T α δ n₂ w₂ := by
  subst hn
  have heq : w₁ = w₂ := funext fun r ↦ hw r.1 r.2 r.2
  subst heq
  rfl

/-- Remark 2.2: Any classical finite $\alpha$-pseudo-chain $w : \mathrm{Fin}\, n \to X$
($1 \le n$) is a $FK$-$\alpha$-pseudo-chain of density $1 - \delta$ for every $\delta > 0$ via the
identity index selections $k = n$ and $i = j = \mathrm{id}$. -/
theorem isFKPseudoChain_of_forall_dist_le {T : X → X} {α δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 1 ≤ n) {w : Fin n → X}
    (hw : ∀ (t : ℕ) (ht : t + 1 < n),
      dist (T (w ⟨t, Nat.lt_of_succ_lt ht⟩)) (w ⟨t + 1, ht⟩) ≤ α) :
    IsFKPseudoChain T α δ n w := by
  refine ⟨n, id, id, ?_, strictMono_id, strictMono_id, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
  · intro t ht
    dsimp only [id]
    have hdiff : ((⟨t + 1, ht⟩ : Fin n) : ℕ) - ((⟨t, Nat.lt_of_succ_lt ht⟩ : Fin n) : ℕ) = 1 :=
      by simp
    rw [hdiff, Function.iterate_one]
    exact hw t ht

/-- Any true orbit `fun n ↦ T^[n] x` is an $\alpha$-pseudo-orbit whenever `0 ≤ α`. -/
theorem isAlphaPseudoOrbit_orbit (T : X → X) {α : ℝ} (hα : 0 ≤ α) (x : X) :
    IsAlphaPseudoOrbit T α (fun n ↦ T^[n] x) := fun i ↦ by
  rw [← Function.iterate_succ_apply' T i x, dist_self]
  exact hα

/-- Remark 2.4(2): Every $\alpha$-pseudo-orbit belongs to $FKPO_{\alpha,\delta}(X, T, N_\delta)$
whenever `0 < δ` and `1 ≤ Nδ`. -/
theorem alphaPseudoOrbitSet_subset_fkPseudoOrbitSet (T : X → X) (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {Nδ : ℕ} (hN : 1 ≤ Nδ) :
    alphaPseudoOrbitSet T α ⊆ fkPseudoOrbitSet T α δ Nδ := by
  intro x hx
  refine ⟨fun i ↦ i, Nat.zero_le Nδ, strictMono_id, fun i ↦ by simpa using hN, ?_⟩
  intro n m hnm
  dsimp only
  refine isFKPseudoChain_of_forall_dist_le hδ (by omega) ?_
  intro t ht
  have h1 : n + (t + 1) = (n + t) + 1 := by omega
  simpa [h1] using hx (n + t)

/-- Remark 2.4(5): $FKPO_{\alpha,\delta}(X, T, N_\delta)$ is monotone increasing in $\alpha$. -/
theorem fkPseudoOrbitSet_mono_alpha (T : X → X) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (δ : ℝ) (Nδ : ℕ) :
    fkPseudoOrbitSet T α₁ δ Nδ ⊆ fkPseudoOrbitSet T α₂ δ Nδ := by
  intro x ⟨s, hs0, hs_mono, hs_step, hs_chain⟩
  refine ⟨s, hs0, hs_mono, hs_step, fun n m hnm ↦ ?_⟩
  obtain ⟨k, i, j, hk, hi, hj, hdist⟩ := hs_chain n m hnm
  exact ⟨k, i, j, hk, hi, hj, fun t ht ↦ (hdist t ht).trans hα⟩

/-- Remark 2.4(3): Alternating true-orbit and arbitrary points
$(x_0, y_1, T^2 x_0, y_3, \dots, T^{2n} x_0, y_{2n+1}, \dots)$ belong to
$FKPO_{\alpha,\delta}(X, T, N_\delta)$ whenever `0 ≤ α`, `1 / 2 < δ`, and `4 ≤ Nδ`, separating
Feldman–Katok pseudo-orbits from classical pseudo-orbits. -/
theorem isFKPseudoOrbit_alternating (T : X → X) {α : ℝ} (hα : 0 ≤ α) {δ : ℝ} (hδ : 1 / 2 < δ)
    {Nδ : ℕ} (hN : 4 ≤ Nδ) (x₀ : X) (y : ℕ → X) :
    IsFKPseudoOrbit T α δ Nδ (fun n ↦ if Even n then T^[n] x₀ else y n) := by
  refine ⟨fun i ↦ 4 * i, Nat.zero_le Nδ, fun a b hab ↦ by dsimp only; omega,
    fun i ↦ by dsimp only; omega, fun n m hnm ↦ ?_⟩
  dsimp only
  let k : ℕ := 2 * (m - n)
  let i : Fin k → Fin (4 * m - 4 * n) := fun t ↦ ⟨2 * t.1, by dsimp [k]; omega⟩
  have hi : StrictMono i := fun a b hab ↦ Fin.lt_def.mpr (by dsimp [i]; omega)
  refine ⟨k, i, i, ?_, hi, hi, ?_⟩
  · have hlen_pos : (0 : ℝ) < ((4 * m - 4 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 - δ < 1 / 2 := by linarith
    have hk_eq : (2 : ℝ) * ((k : ℕ) : ℝ) = ((4 * m - 4 * n : ℕ) : ℝ) := by
      have hnat : 2 * k = 4 * m - 4 * n := by dsimp [k]; omega
      exact_mod_cast hnat
    calc (1 - δ) * ((4 * m - 4 * n : ℕ) : ℝ)
        < (1 / 2 : ℝ) * ((4 * m - 4 * n : ℕ) : ℝ) := mul_lt_mul_of_pos_right h1 hlen_pos
      _ = (k : ℝ) := by linarith
  · intro t ht
    have hev0 : Even (4 * n + 2 * t) := ⟨2 * n + t, by omega⟩
    have hev1 : Even (4 * n + 2 * (t + 1)) := ⟨2 * n + t + 1, by omega⟩
    have hdiff : 2 * (t + 1) - 2 * t = 2 := by omega
    have hidx : 2 + (4 * n + 2 * t) = 4 * n + 2 * (t + 1) := by omega
    dsimp only [i]
    rw [hdiff, ite_eq_left_of_eq_true _ _ (eq_true hev0),
      ite_eq_left_of_eq_true _ _ (eq_true hev1),
      ← Function.iterate_add_apply, hidx, dist_self]
    exact hα

/-- Remark 2.4(4): If $\delta n < 1$, then any $FK$-$\alpha$-pseudo-chain
$w : \mathrm{Fin}\, n \to X$ of density $1 - \delta$ must use all $n$ indices ($k = n$). -/
theorem exists_full_chain_of_isFKPseudoChain_of_mul_lt_one {T : X → X} {α δ : ℝ}
    {n : ℕ} (hn : δ * (n : ℝ) < 1) {w : Fin n → X} (hw : IsFKPseudoChain T α δ n w) :
    ∀ (t : ℕ) (ht : t + 1 < n),
      dist (T (w ⟨t, Nat.lt_of_succ_lt ht⟩)) (w ⟨t + 1, ht⟩) ≤ α := by
  obtain ⟨k, i, j, hk, hi, hj, hdist⟩ := hw
  have hk_le : k ≤ n := by simpa using Fintype.card_le_of_injective i hi.injective
  have hk_eq : k = n := by
    by_contra hne
    have hlt : k + 1 ≤ n := by omega
    have hcast : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith
  subst hk_eq
  have h_eq_id : ∀ f : Fin k → Fin k, StrictMono f → f = id := by
    intro f hf
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, rfl⟩
    have hsum_eq : ∑ r : Fin k, (r : ℕ) = ∑ r : Fin k, (f r : ℕ) := by
      simpa using (Equiv.ofBijective f hbij).sum_comp (fun r : Fin k ↦ (r : ℕ)) |>.symm
    have hle : ∀ r ∈ (Finset.univ : Finset (Fin k)), (r : ℕ) ≤ (f r : ℕ) :=
      fun r _ ↦ hf.id_le r
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    exact funext fun r ↦ Fin.ext (hall r (Finset.mem_univ r)).symm
  have hi_eq : i = id := h_eq_id i hi
  have hj_eq : j = id := h_eq_id j hj
  intro t ht
  have hd := hdist t ht
  rw [hi_eq, hj_eq] at hd
  dsimp only [id] at hd
  have hdiff : ((⟨t + 1, ht⟩ : Fin k) : ℕ) - ((⟨t, Nat.lt_of_succ_lt ht⟩ : Fin k) : ℕ) = 1 :=
    by simp
  rw [hdiff, Function.iterate_one] at hd
  exact hd

end BasicProperties

section ShiftAndClosedness

variable {X : Type*} [PseudoMetricSpace X]

/-- Proposition 2.5 (shift invariance): $FKPO_{\alpha,\delta}(X, T, N_\delta)$ is forward
invariant under the one-sided shift $\sigma$. -/
theorem oneSidedShift_mem_fkPseudoOrbitSet {T : X → X} {α δ : ℝ} {Nδ : ℕ} {x : ℕ → X}
    (hx : x ∈ fkPseudoOrbitSet T α δ Nδ) :
    Dynamics.oneSidedShift x ∈ fkPseudoOrbitSet T α δ Nδ := by
  obtain ⟨s, hs0, hs_mono, hs_step, hs_chain⟩ := hx
  by_cases hs_zero : s 0 = 0
  · refine ⟨fun i ↦ s (i + 1) - 1, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have hs1_pos : 1 ≤ s 1 := by
        have hlt := hs_mono Nat.zero_lt_one
        omega
      have hs1_step := hs_step 0
      omega
    · intro a b hab
      dsimp only
      have hlt : s (a + 1) < s (b + 1) := hs_mono (Nat.add_lt_add_right hab 1)
      have ha1 : 1 ≤ s (a + 1) := by
        have := hs_mono (show 0 < a + 1 by omega)
        omega
      omega
    · intro i
      dsimp only
      have hi1 : 1 ≤ s (i + 1) := by
        have := hs_mono (show 0 < i + 1 by omega)
        omega
      have hi2 : 1 ≤ s (i + 2) := by
        have := hs_mono (show 0 < i + 2 by omega)
        omega
      have hstep := hs_step (i + 1)
      omega
    · intro n m hnm
      dsimp only
      have hn1 : 1 ≤ s (n + 1) := by
        have := hs_mono (show 0 < n + 1 by omega)
        omega
      have hm1 : 1 ≤ s (m + 1) := by
        have := hs_mono (show 0 < m + 1 by omega)
        omega
      have hlen : (s (m + 1) - 1) - (s (n + 1) - 1) = s (m + 1) - s (n + 1) := by omega
      refine (isFKPseudoChain_congr hlen fun r _ _ ↦ ?_).mpr
        (hs_chain (n + 1) (m + 1) (Nat.add_lt_add_right hnm 1))
      rw [Dynamics.oneSidedShift_apply]
      congr 1
      omega
  · refine ⟨fun i ↦ s i - 1, by dsimp only; omega, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only
      have ha : 1 ≤ s a := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs_zero)
        (hs_mono.monotone (Nat.zero_le a))
      have hlt := hs_mono hab
      omega
    · intro i
      dsimp only
      have hi : 1 ≤ s i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs_zero)
        (hs_mono.monotone (Nat.zero_le i))
      have hi1 : 1 ≤ s (i + 1) := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs_zero)
        (hs_mono.monotone (Nat.zero_le (i + 1)))
      have hstep := hs_step i
      omega
    · intro n m hnm
      dsimp only
      have hn : 1 ≤ s n := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs_zero)
        (hs_mono.monotone (Nat.zero_le n))
      have hm : 1 ≤ s m := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hs_zero)
        (hs_mono.monotone (Nat.zero_le m))
      have hlen : (s m - 1) - (s n - 1) = s m - s n := by omega
      refine (isFKPseudoChain_congr hlen fun r _ _ ↦ ?_).mpr (hs_chain n m hnm)
      rw [Dynamics.oneSidedShift_apply]
      congr 1
      omega

/-- Mapping form of Proposition 2.5: `Dynamics.oneSidedShift` maps
$FKPO_{\alpha,\delta}(X, T, N_\delta)$ into itself. -/
theorem mapsTo_oneSidedShift_fkPseudoOrbitSet (T : X → X) (α δ : ℝ) (Nδ : ℕ) :
    MapsTo Dynamics.oneSidedShift (fkPseudoOrbitSet T α δ Nδ) (fkPseudoOrbitSet T α δ Nδ) :=
  fun _ hx ↦ oneSidedShift_mem_fkPseudoOrbitSet hx

/-- Iterated shift invariance of $FKPO_{\alpha,\delta}(X, T, N_\delta)$. -/
theorem iterate_oneSidedShift_mem_fkPseudoOrbitSet {T : X → X} {α δ : ℝ} {Nδ : ℕ}
    {x : ℕ → X} (hx : x ∈ fkPseudoOrbitSet T α δ Nδ) (k : ℕ) :
    Dynamics.oneSidedShift^[k] x ∈ fkPseudoOrbitSet T α δ Nδ :=
  (mapsTo_oneSidedShift_fkPseudoOrbitSet T α δ Nδ).iterate k hx

private lemma exists_infinite_agree_prefix (sSeq : ℕ → ℕ → ℕ) (B : ℕ → ℕ)
    (hB : ∀ h i, sSeq h i ≤ B i) {S : Set ℕ} (hS : S.Infinite) (m : ℕ) :
    ∃ S' ⊆ S, S'.Infinite ∧ ∀ a ∈ S', ∀ b ∈ S', ∀ r ≤ m, sSeq a r = sSeq b r := by
  let f : S → (Π r : Fin (m + 1), Set.Iic (B r.1)) :=
    fun h r ↦ ⟨sSeq h.1 r.1, hB h.1 r.1⟩
  have : Infinite S := hS.to_subtype
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber f
  let S' : Set ℕ := Subtype.val '' (f ⁻¹' {y})
  refine ⟨S', fun _ ⟨h, _, heq⟩ ↦ heq ▸ h.2,
    (Set.infinite_coe_iff.mp hy_inf).image Subtype.val_injective.injOn, ?_⟩
  rintro a ⟨ha, hfa, rfl⟩ b ⟨hb, hfb, rfl⟩ r hr
  have h1 : f ha ⟨r, Nat.lt_succ_of_le hr⟩ = y ⟨r, Nat.lt_succ_of_le hr⟩ :=
    congrFun hfa ⟨r, Nat.lt_succ_of_le hr⟩
  have h2 : f hb ⟨r, Nat.lt_succ_of_le hr⟩ = y ⟨r, Nat.lt_succ_of_le hr⟩ :=
    congrFun hfb ⟨r, Nat.lt_succ_of_le hr⟩
  exact congrArg Subtype.val (h1.trans h2.symm)

private lemma exists_subseq_prefix_stabilize (sSeq : ℕ → ℕ → ℕ) (B : ℕ → ℕ)
    (hB : ∀ h i, sSeq h i ≤ B i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (l h : ℕ), l ≤ h → ∀ r ≤ l, sSeq (φ h) r = sSeq (φ l) r := by
  choose step hstep_sub hstep_inf hstep_eq using
    fun (m : ℕ) (S : {S : Set ℕ // S.Infinite}) ↦ exists_infinite_agree_prefix sSeq B hB S.2 m
  obtain ⟨S₀, _, hS₀_inf, hS₀_eq⟩ :=
    exists_infinite_agree_prefix sSeq B hB Set.infinite_univ 0
  let T : ℕ → {S : Set ℕ // S.Infinite} := Nat.rec
    ⟨S₀, hS₀_inf⟩
    fun m prev ↦ ⟨step (m + 1) prev, hstep_inf (m + 1) prev⟩
  have hT_anti : Antitone fun m ↦ (T m).1 :=
    antitone_nat_of_succ_le fun m ↦ hstep_sub (m + 1) (T m)
  have hT_eq : ∀ m, ∀ a ∈ (T m).1, ∀ b ∈ (T m).1, ∀ r ≤ m, sSeq a r = sSeq b r := by
    intro m
    cases m with
    | zero => exact hS₀_eq
    | succ m => exact hstep_eq (m + 1) (T m)
  have hnext : ∀ (m k : ℕ), ∃ n ∈ (T (m + 1)).1, k < n := fun m k ↦
    (T (m + 1)).2.exists_gt k
  let φ : ℕ → ℕ := Nat.rec
    (T 0).2.nonempty.some
    fun m prev ↦ (hnext m prev).choose
  have hφ_mem : ∀ m, φ m ∈ (T m).1 := by
    intro m
    cases m with
    | zero => exact (T 0).2.nonempty.some_mem
    | succ m => exact (hnext m (φ m)).choose_spec.1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (hnext m (φ m)).choose_spec.2
  refine ⟨φ, hφ_mono, fun l h hlh r hr ↦ ?_⟩
  exact hT_eq l (φ h) (hT_anti hlh (hφ_mem h)) (φ l) (hφ_mem l) r hr

/-- Proposition 2.5 (closedness): for a continuous map $T : X \to X$ on a metric space $X$,
$FKPO_{\alpha,\delta}(X, T, N_\delta)$ is closed in the product space $X^{\mathbb{N}}$. -/
theorem isClosed_fkPseudoOrbitSet {Y : Type*} [MetricSpace Y] {T : Y → Y} (hT : Continuous T)
    (α δ : ℝ) (Nδ : ℕ) :
    IsClosed (fkPseudoOrbitSet T α δ Nδ) := by
  refine IsSeqClosed.isClosed fun xSeq x hxSeq hlim ↦ ?_
  choose sSeq hs0_seq hs_mono_seq hs_step_seq hs_chain_seq using hxSeq
  have hbound : ∀ h i, sSeq h i ≤ (i + 1) * Nδ := by
    intro h i
    induction i with
    | zero => simpa using hs0_seq h
    | succ i ih =>
      have hst := hs_step_seq h i
      calc sSeq h (i + 1) ≤ sSeq h i + Nδ := by omega
        _ ≤ (i + 1) * Nδ + Nδ := Nat.add_le_add_right ih Nδ
        _ = (i + 1 + 1) * Nδ := by ring
  obtain ⟨φ, hφ_mono, hφ_stab⟩ :=
    exists_subseq_prefix_stabilize sSeq (fun i ↦ (i + 1) * Nδ) hbound
  let s : ℕ → ℕ := fun i ↦ sSeq (φ i) i
  refine ⟨s, hs0_seq (φ 0), ?_, ?_, ?_⟩
  · intro a b hab
    have heq : sSeq (φ b) a = s a := hφ_stab a b hab.le a le_rfl
    rw [← heq]
    exact hs_mono_seq (φ b) hab
  · intro i
    have heq : sSeq (φ (i + 1)) i = s i := hφ_stab i (i + 1) (Nat.le_succ i) i le_rfl
    change sSeq (φ (i + 1)) (i + 1) - s i ≤ Nδ
    rw [← heq]
    exact hs_step_seq (φ (i + 1)) i
  · intro n m hnm
    let L : ℕ := s m - s n
    let Witness := Σ k : Fin (L + 1), (Fin k.1 → Fin L) × (Fin k.1 → Fin L)
    let Hset : Set ℕ := Set.Ici m
    have hH_inf : Hset.Infinite := Set.Ici_infinite m
    have hex_w : ∀ h ∈ Hset, ∃ w : Witness,
        (1 - δ) * (L : ℝ) < (w.1.1 : ℝ) ∧ StrictMono w.2.1 ∧ StrictMono w.2.2 ∧
        ∀ (t : ℕ) (ht : t + 1 < w.1.1),
          dist (T^[((w.2.2 ⟨t + 1, ht⟩ : ℕ) - (w.2.2 ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ))]
            (xSeq (φ h) (s n + (w.2.1 ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ))))
            (xSeq (φ h) (s n + (w.2.1 ⟨t + 1, ht⟩ : ℕ))) ≤ α := by
      intro h hh
      have hsn_eq : sSeq (φ h) n = s n := hφ_stab n h (hnm.le.trans hh) n le_rfl
      have hsm_eq : sSeq (φ h) m = s m := hφ_stab m h hh m le_rfl
      have hlen_eq : sSeq (φ h) m - sSeq (φ h) n = L := by dsimp [L]; omega
      have hch := (isFKPseudoChain_congr hlen_eq (w₂ := fun r : Fin L ↦ xSeq (φ h) (s n + r.1))
        fun r _ _ ↦ by dsimp only; rw [hsn_eq]).mp (hs_chain_seq (φ h) n m hnm)
      obtain ⟨k, i, j, hk, hi, hj, hdist⟩ := hch
      have hk_le : k ≤ L := by
        simpa using Fintype.card_le_of_injective i hi.injective
      exact ⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, i, j⟩, hk, hi, hj, hdist⟩
    choose wOf hwOf using hex_w
    let fW : Hset → Witness := fun h ↦ wOf h.1 h.2
    have : Infinite Hset := hH_inf.to_subtype
    obtain ⟨w₀, hw₀_inf⟩ := Finite.exists_infinite_fiber fW
    let H' : Set ℕ := Subtype.val '' (fW ⁻¹' {w₀})
    have hH'_inf : H'.Infinite :=
      (Set.infinite_coe_iff.mp hw₀_inf).image Subtype.val_injective.injOn
    have hH'_freq : ∃ᶠ h in atTop, h ∈ H' := Nat.frequently_atTop_iff_infinite.mpr hH'_inf
    have hlim_sub : Tendsto (xSeq ∘ φ) atTop (𝓝 x) := hlim.comp hφ_mono.tendsto_atTop
    obtain ⟨h₀, ⟨hsub₀, hfw₀, _⟩⟩ := hH'_inf.nonempty
    have hw₀_eq : wOf hsub₀.1 hsub₀.2 = w₀ := hfw₀
    refine ⟨w₀.1.1, w₀.2.1, w₀.2.2, ?_, ?_, ?_, ?_⟩
    · exact hw₀_eq ▸ (hwOf hsub₀.1 hsub₀.2).1
    · exact hw₀_eq ▸ (hwOf hsub₀.1 hsub₀.2).2.1
    · exact hw₀_eq ▸ (hwOf hsub₀.1 hsub₀.2).2.2.1
    · intro t ht
      let d : ℕ := (w₀.2.2 ⟨t + 1, ht⟩ : ℕ) - (w₀.2.2 ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ)
      let c₁ : ℕ := s n + (w₀.2.1 ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ)
      let c₂ : ℕ := s n + (w₀.2.1 ⟨t + 1, ht⟩ : ℕ)
      have hc₁ : Tendsto (fun h ↦ xSeq (φ h) c₁) atTop (𝓝 (x c₁)) :=
        (tendsto_pi_nhds.mp hlim_sub) c₁
      have hc₂ : Tendsto (fun h ↦ xSeq (φ h) c₂) atTop (𝓝 (x c₂)) :=
        (tendsto_pi_nhds.mp hlim_sub) c₂
      have hdist_tendsto :
          Tendsto (fun h ↦ dist (T^[d] (xSeq (φ h) c₁)) (xSeq (φ h) c₂)) atTop
            (𝓝 (dist (T^[d] (x c₁)) (x c₂))) :=
        ((hT.iterate d).tendsto (x c₁) |>.comp hc₁).dist hc₂
      have hfreq : ∃ᶠ h in atTop, dist (T^[d] (xSeq (φ h) c₁)) (xSeq (φ h) c₂) ≤ α := by
        refine hH'_freq.mono fun h hh ↦ ?_
        rcases hh with ⟨hsub, hfw, rfl⟩
        have hw_spec := (hwOf hsub.1 hsub.2).2.2.2
        have hfw_eq : wOf hsub.1 hsub.2 = w₀ := hfw
        generalize hw_gen : wOf hsub.1 hsub.2 = w_gen at hw_spec hfw_eq
        subst hfw_eq
        exact hw_spec t ht
      exact le_of_tendsto_of_frequently hdist_tendsto hfreq

/-- Compactness of $FKPO_{\alpha,\delta}(X, T, N_\delta)$ in $X^{\mathbb{N}}$ when $X$ is a
compact metric space and $T : X \to X$ is continuous. -/
theorem isCompact_fkPseudoOrbitSet {Y : Type*} [MetricSpace Y] [CompactSpace Y] {T : Y → Y}
    (hT : Continuous T) (α δ : ℝ) (Nδ : ℕ) :
    IsCompact (fkPseudoOrbitSet T α δ Nδ) :=
  (isClosed_fkPseudoOrbitSet hT α δ Nδ).isCompact

end ShiftAndClosedness

end Papers.arxiv_2305_04057
