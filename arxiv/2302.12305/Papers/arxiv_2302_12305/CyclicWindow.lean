module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Coded Matrix Computations for D2D-enabled Linearized
   Federated Learning", arXiv:2302.12305 (v1), https://arxiv.org/abs/2302.12305v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cyclic Submatrix Support Windows and Hall Matchings (`arXiv:2302.12305`)

This module formalizes the cyclic block-column support windows $T_i$ assigned to the $k_A$ active
and $s$ passive edge clients in the homogeneous distributed matrix-vector multiplication scheme,
establishes D2D communication fan-out and data-access fraction bounds, proves Hall's marriage
condition and the existence of a perfect matching between any $k_A$ responding clients and the
$k_A$ data block-columns, and records the counterexample for the off-by-one pseudocode typo in
Algorithm 1.

## Main declarations

* `windowWeight`: window cardinality $\omega_A = s + 1$.
* `clientResidue`: reduction modulo $k_A$ mapping client indices in $\mathrm{Fin}\,(k_A + s)$ to
  $\mathrm{Fin}\,k_A$.
* `supportWindow`: cyclic support window
  $T_i = \{i, i+1, \dots, i + \omega_A - 1\} \pmod{k_A} \subseteq \mathrm{Fin}\,k_A$.
* `activeReceiversOfBlock`, `card_activeReceiversOfBlock_eq`: exact active-client reception count
  $s + 1$ (so each active client transmits its block-column to $\omega_A - 1 = s$ other active
  clients).
* `card_biUnion_supportWindow_ge`: cyclic interval union cardinality lower bound
  $\lvert \bigcup_{j \in \Delta} T_j \rvert \ge \min(\omega_A + \lvert \Delta \rvert - 1, k_A)$.
* `hall_cond_kA_clients`, `exists_bijective_matching_kA_clients`: verification of Hall's marriage
  condition and existence of a bijective matching $\sigma : \mathcal{C} \simeq \mathrm{Fin}\,k_A$
  with $\sigma(c) \in T_{c.1}$ for every $k_A$-subset $\mathcal{C}$ of clients.
* `literalSupportWindow`, `literalSupportWindow_hall_fails_example`: counterexample showing that
  omitting $i$ from $T_i$ (as printed in Algorithm 1 line 4) violates Hall's condition.

## Source correspondence

* Section 3, Algorithm 1 (`Alg:New_matvec`, `icassp_sub_edited.tex` lines 251–269) & prose
  (line 273): `windowWeight`, `supportWindow`, `supportWindow_passive_eq`,
  `card_activeReceiversOfBlock_eq`.
* Section 3, Proof of Theorem 1 (`thm:matvec`, `icassp_sub_edited.tex` lines 286–310):
  `card_supportWindow`, `card_biUnion_supportWindow_ge`, `hall_cond_kA_clients`,
  `exists_bijective_matching_kA_clients`.

## Formalization Notes

* Algorithm 1 line 4 (`icassp_sub_edited.tex:260`) writes
  $T_i = \{i+1, \dots, i + \omega_A - 1\} \pmod{k_A}$, omitting $i$ itself (contradicting
  line 273, line 290, Example 1 / Fig. 1, and Theorem 1). `literalSupportWindow_hall_fails_example`
  shows that Hall's condition fails at $k_A = 2, s = 1$ under the literal formula.
-/

public section

namespace Papers.arxiv_2302_12305

/-- The submatrix combination weight $\omega_A = s + 1$ in Algorithm 1. -/
@[expose] def windowWeight (s : ℕ) : ℕ :=
  s + 1

/-- Untagged unfolding equation for `windowWeight`. -/
theorem windowWeight_def (s : ℕ) : windowWeight s = s + 1 :=
  rfl

/-- Canonical residue modulo `k_A` of a client index in `Fin (k_A + s)`. -/
@[expose] def clientResidue (k_A s : ℕ) (hk : 0 < k_A) (i : Fin (k_A + s)) : Fin k_A :=
  ⟨i.val % k_A, Nat.mod_lt _ hk⟩

/-- Evaluation of `clientResidue`. -/
@[simp]
theorem val_clientResidue (k_A s : ℕ) (hk : 0 < k_A) (i : Fin (k_A + s)) :
    (clientResidue k_A s hk i).val = i.val % k_A :=
  rfl

/-- The cyclic support window
$T_i = \{i, i + 1, \dots, i + s\} \pmod{k_A} \subseteq \mathrm{Fin}\,k_A$
assigned to client $W_i$ ($0 \le i < k_A + s$). -/
@[expose] def supportWindow (k_A s : ℕ) (hk : 0 < k_A) (i : Fin (k_A + s)) : Finset (Fin k_A) :=
  Finset.univ.image fun d : Fin (windowWeight s) ↦
    ⟨(i.val + d.val) % k_A, Nat.mod_lt _ hk⟩

/-- Untagged definition of `supportWindow`. -/
theorem supportWindow_def (k_A s : ℕ) (hk : 0 < k_A) (i : Fin (k_A + s)) :
    supportWindow k_A s hk i =
      Finset.univ.image fun d : Fin (windowWeight s) ↦
        ⟨(i.val + d.val) % k_A, Nat.mod_lt _ hk⟩ :=
  rfl

/-- Membership characterization for `supportWindow`. -/
@[simp]
theorem mem_supportWindow_iff {k_A s : ℕ} {hk : 0 < k_A} {i : Fin (k_A + s)} {q : Fin k_A} :
    q ∈ supportWindow k_A s hk i ↔ ∃ d : Fin (windowWeight s), (i.val + d.val) % k_A = q.val := by
  simp only [supportWindow, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]

/-- Helper: `(a + b) % k` when `a < k` and `b < k`. -/
private lemma add_mod_eq_ite {a b k : ℕ} (ha : a < k) (hb : b < k) :
    (a + b) % k = if a + b < k then a + b else a + b - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Modular equality `(i + d₁) % k = (i + d₂) % k` with `d₁, d₂ < k` implies `d₁ = d₂`. -/
theorem eq_of_add_mod_eq {i d₁ d₂ k : ℕ} (hk : 0 < k) (hd₁ : d₁ < k) (hd₂ : d₂ < k)
    (h : (i + d₁) % k = (i + d₂) % k) : d₁ = d₂ := by
  have hi : i % k < k := Nat.mod_lt _ hk
  have h1 : (i + d₁) % k = (i % k + d₁) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd₁]
  have h2 : (i + d₂) % k = (i % k + d₂) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd₂]
  rw [h1, h2, add_mod_eq_ite hi hd₁, add_mod_eq_ite hi hd₂] at h
  split_ifs at h <;> omega

/-- Two clients with the same residue modulo `k_A` share the exact same support window. -/
theorem supportWindow_eq_of_mod_eq {k_A s : ℕ} {hk : 0 < k_A} {i₁ i₂ : Fin (k_A + s)}
    (h : i₁.val % k_A = i₂.val % k_A) :
    supportWindow k_A s hk i₁ = supportWindow k_A s hk i₂ := by
  ext q
  simp only [mem_supportWindow_iff]
  constructor <;> rintro ⟨d, hd⟩ <;> refine ⟨d, ?_⟩
  · rw [← hd, Nat.add_mod i₂.val, ← h, ← Nat.add_mod]
  · rw [← hd, Nat.add_mod i₁.val, h, ← Nat.add_mod]

/-- Passive client $W_{k_A + j}$ ($0 \le j < s$) has the exact same support window as active
client $W_j$. -/
@[simp]
theorem supportWindow_passive_eq {k_A s : ℕ} (hs : s < k_A) (j : Fin s) :
    supportWindow k_A s (Nat.zero_lt_of_lt hs) ⟨k_A + j.val, by omega⟩ =
      supportWindow k_A s (Nat.zero_lt_of_lt hs) ⟨j.val, by omega⟩ := by
  apply supportWindow_eq_of_mod_eq
  simp [Nat.add_mod_left]

/-- Every client's support window is nonempty. -/
theorem supportWindow_nonempty {k_A s : ℕ} (hk : 0 < k_A) (i : Fin (k_A + s)) :
    (supportWindow k_A s hk i).Nonempty := by
  refine ⟨⟨i.val % k_A, Nat.mod_lt _ hk⟩, ?_⟩
  rw [mem_supportWindow_iff]
  exact ⟨⟨0, Nat.zero_lt_succ s⟩, by simp⟩

/-- Each client's support window has exact cardinality $\omega_A = s + 1$ whenever $s < k_A$. -/
@[simp]
theorem card_supportWindow {k_A s : ℕ} (hs : s < k_A) (i : Fin (k_A + s)) :
    (supportWindow k_A s (Nat.zero_lt_of_lt hs) i).card = windowWeight s := by
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  rw [supportWindow, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin, windowWeight]
  · intro d₁ d₂ h
    have hmod : (i.val + d₁.val) % k_A = (i.val + d₂.val) % k_A := congrArg Fin.val h
    have hd₁ : d₁.val < k_A := Nat.lt_of_lt_of_le d₁.isLt hs
    have hd₂ : d₂.val < k_A := Nat.lt_of_lt_of_le d₂.isLt hs
    exact Fin.ext (eq_of_add_mod_eq hk hd₁ hd₂ hmod)

/-- The active clients whose coded submatrices involve block-column $\mathbf{A}_q$. -/
def activeReceiversOfBlock (k_A s : ℕ) (hs : s < k_A) (q : Fin k_A) : Finset (Fin k_A) :=
  Finset.univ.filter fun i : Fin k_A ↦
    q ∈ supportWindow k_A s (Nat.zero_lt_of_lt hs) ⟨i.val, Nat.lt_add_right s i.isLt⟩

/-- Membership in `activeReceiversOfBlock`. -/
@[simp]
theorem mem_activeReceiversOfBlock_iff {k_A s : ℕ} {hs : s < k_A} {q i : Fin k_A} :
    i ∈ activeReceiversOfBlock k_A s hs q ↔
      q ∈ supportWindow k_A s (Nat.zero_lt_of_lt hs) ⟨i.val, Nat.lt_add_right s i.isLt⟩ := by
  simp [activeReceiversOfBlock]

/-- Helper: cyclic subtraction characterization `(q + k - d) % k = i` iff `(i + d) % k = q`
when `i, q, d < k`. -/
private lemma cyclic_sub_eq_iff {i q d k : ℕ} (hi : i < k) (hq : q < k) (hd : d < k) :
    (q + k - d) % k = i ↔ (i + d) % k = q := by
  have h1 : (q + k - d) % k = if d ≤ q then q - d else q + k - d := by
    split_ifs with h
    · have : q + k - d = (q - d) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, add_mod_eq_ite hi hd]
  split_ifs <;> omega

/-- Exactly $s + 1$ active clients (including $W_q$ itself) use block-column $\mathbf{A}_q$,
so $W_q$ sends $\mathbf{A}_q$ to $\omega_A - 1 = s$ other active clients. -/
theorem card_activeReceiversOfBlock_eq {k_A s : ℕ} (hs : s < k_A) (q : Fin k_A) :
    (activeReceiversOfBlock k_A s hs q).card = s + 1 := by
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  let f : Fin (s + 1) → Fin k_A := fun d ↦ ⟨(q.val + k_A - d.val) % k_A, Nat.mod_lt _ hk⟩
  have h_eq : activeReceiversOfBlock k_A s hs q = Finset.univ.image f := by
    ext i
    simp only [mem_activeReceiversOfBlock_iff, mem_supportWindow_iff, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.ext_iff, f, windowWeight]
    constructor
    · rintro ⟨d, hd⟩
      have hd_lt : d.val < k_A := Nat.lt_of_lt_of_le d.isLt hs
      exact ⟨d, (cyclic_sub_eq_iff i.isLt q.isLt hd_lt).mpr hd⟩
    · rintro ⟨d, hd⟩
      have hd_lt : d.val < k_A := Nat.lt_of_lt_of_le d.isLt hs
      exact ⟨d, (cyclic_sub_eq_iff i.isLt q.isLt hd_lt).mp hd⟩
  rw [h_eq, Finset.card_image_of_injective]
  · simp
  · intro d₁ d₂ h
    have hval : (q.val + k_A - d₁.val) % k_A = (q.val + k_A - d₂.val) % k_A := congrArg Fin.val h
    have hd₁ : d₁.val < k_A := Nat.lt_of_lt_of_le d₁.isLt hs
    have hd₂ : d₂.val < k_A := Nat.lt_of_lt_of_le d₂.isLt hs
    have hi₁ : (q.val + k_A - d₁.val) % k_A < k_A := Nat.mod_lt _ hk
    have eq1 := (cyclic_sub_eq_iff hi₁ q.isLt hd₁).mp rfl
    have eq2 := (cyclic_sub_eq_iff hi₁ q.isLt hd₂).mp hval.symm
    exact Fin.ext (eq_of_add_mod_eq hk hd₁ hd₂ (eq1.trans eq2.symm))

/-- Each client accesses a fraction $(s + 1) / k_A$ of the $k_A$ block-columns of $\mathbf{A}$. -/
theorem client_block_access_fraction {k_A s : ℕ} (hs : s < k_A) (i : Fin (k_A + s)) :
    ((supportWindow k_A s (Nat.zero_lt_of_lt hs) i).card : ℚ) / (k_A : ℚ) =
      (s + 1 : ℚ) / (k_A : ℚ) := by
  rw [card_supportWindow hs i, windowWeight]
  push_cast
  rfl

/-- Union of unit-step intervals `[a, a + s]` over a nonempty finite set of natural numbers
contains at least `s + S.card` elements. -/
private lemma card_biUnion_Icc_ge (s : ℕ) :
    ∀ (m : ℕ) (S : Finset ℕ), S.card = m → S.Nonempty →
      s + S.card ≤ (S.biUnion fun a ↦ Finset.Icc a (a + s)).card
  | 0, _, hcard, hne => by
    rw [Finset.card_eq_zero.mp hcard] at hne
    exact absurd hne Finset.not_nonempty_empty
  | 1, S, hcard, _ => by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.singleton_biUnion, Nat.card_Icc, Finset.card_singleton]
    omega
  | n + 2, S, hcard, hne => by
    let mx := S.max' hne
    let S' := S.erase mx
    have hmx_mem : mx ∈ S := Finset.max'_mem S hne
    have hS'_card : S'.card = n + 1 := by
      rw [Finset.card_erase_of_mem hmx_mem, hcard]
      rfl
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have ih := card_biUnion_Icc_ge s (n + 1) S' hS'_card hS'_ne
    have h_sub : (S'.biUnion fun a ↦ Finset.Icc a (a + s)) ⊆
        (S.biUnion fun a ↦ Finset.Icc a (a + s)) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_of_mem_erase ha, hxa⟩
    have h_new_mem : mx + s ∈ (S.biUnion fun a ↦ Finset.Icc a (a + s)) :=
      Finset.mem_biUnion.mpr ⟨mx, hmx_mem, Finset.right_mem_Icc.mpr (Nat.le_add_right mx s)⟩
    have h_new_not_mem : mx + s ∉ (S'.biUnion fun a ↦ Finset.Icc a (a + s)) := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hxa⟩
      have ha_lt : a < mx := lt_of_le_of_ne (Finset.le_max' S a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha)
      have hle : mx + s ≤ a + s := (Finset.mem_Icc.mp hxa).2
      omega
    have h_insert_sub : insert (mx + s) (S'.biUnion fun a ↦ Finset.Icc a (a + s)) ⊆
        (S.biUnion fun a ↦ Finset.Icc a (a + s)) :=
      Finset.insert_subset h_new_mem h_sub
    have h_le_card := Finset.card_le_card h_insert_sub
    rw [Finset.card_insert_of_notMem h_new_not_mem] at h_le_card
    omega

/-- Helper: cyclic rotation `(r + k - u) % k` is injective on `[0, k)`. -/
private lemma rot_inj_of_lt {x y u k : ℕ} (hx : x < k) (hy : y < k) (hu : u < k)
    (h : (x + k - u) % k = (y + k - u) % k) : x = y := by
  have hx' := (cyclic_sub_eq_iff (Nat.mod_lt _ (by omega)) hx hu).mp rfl
  have hy' := (cyclic_sub_eq_iff (Nat.mod_lt _ (by omega)) hy hu).mp h.symm
  rw [← hx', ← hy']

/-- Helper: cyclic rotation commutes with addition modulo `k`. -/
private lemma rot_add_mod_eq {r d u k : ℕ} (hr : r < k) (hd : d < k) (hu : u < k) :
    ((r + d) % k + k - u) % k = ((r + k - u) % k + d) % k := by
  set rot_r := (r + k - u) % k
  have hrot_lt : rot_r < k := Nat.mod_lt _ (by omega)
  have h1 : (rot_r + u) % k = r := (cyclic_sub_eq_iff hrot_lt hr hu).mp rfl
  have h2 : ((rot_r + d) % k + u) % k = (r + d) % k := by
    calc
      ((rot_r + d) % k + u) % k = (rot_r + d + u) % k := by
        rw [Nat.add_mod ((rot_r + d) % k), Nat.mod_mod, ← Nat.add_mod]
      _ = ((rot_r + u) + d) % k := by congr 1; omega
      _ = ((rot_r + u) % k + d % k) % k := Nat.add_mod _ _ _
      _ = (r + d % k) % k := by rw [h1]
      _ = (r % k + d % k) % k := by rw [Nat.mod_eq_of_lt hr]
      _ = (r + d) % k := (Nat.add_mod r d k).symm
  have hrot_d_lt : (rot_r + d) % k < k := Nat.mod_lt _ (by omega)
  exact (cyclic_sub_eq_iff hrot_d_lt (Nat.mod_lt _ (by omega)) hu).mpr h2

/-- **Cyclic interval union lower bound** (Theorem 1 proof, Step 1): for any nonempty subset
$\Delta \subseteq \mathrm{Fin}\,k_A$ of starting indices, the union of cyclic windows of length
$\omega_A = s + 1$ covers at least $\min(\omega_A + \lvert \Delta \rvert - 1, k_A)$ indices. -/
theorem card_biUnion_supportWindow_ge {k_A s : ℕ} (hs : s < k_A) (Δ : Finset (Fin k_A))
    (hΔ : Δ.Nonempty) :
    min (windowWeight s + Δ.card - 1) k_A ≤
      (Δ.biUnion fun r : Fin k_A ↦
        supportWindow k_A s (Nat.zero_lt_of_lt hs) ⟨r.val, Nat.lt_add_right s r.isLt⟩).card := by
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  set U := Δ.biUnion fun r : Fin k_A ↦
    supportWindow k_A s hk ⟨r.val, Nat.lt_add_right s r.isLt⟩
  by_cases hU_full : U = Finset.univ
  · rw [hU_full, Finset.card_univ, Fintype.card_fin]
    exact min_le_right _ _
  · have hex_miss : ∃ u : Fin k_A, u ∉ U := by
      by_contra h_all
      push Not at h_all
      apply hU_full
      ext x
      simp [h_all x]
    rcases hex_miss with ⟨u, hu⟩
    let rot : Fin k_A → Fin k_A := fun x ↦ ⟨(x.val + k_A - u.val) % k_A, Nat.mod_lt _ hk⟩
    have hrot_inj : Function.Injective rot := by
      intro x y h
      exact Fin.ext (rot_inj_of_lt x.isLt y.isLt u.isLt (congrArg Fin.val h))
    have h_no_wrap : ∀ r ∈ Δ, (rot r).val + s < k_A := by
      intro r hr
      by_contra h_wrap
      push Not at h_wrap
      have h_u_mem : u ∈ U := by
        apply Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
        rw [mem_supportWindow_iff]
        let dval := k_A - (rot r).val
        have hd_lt : dval < windowWeight s := by
          rw [windowWeight]
          omega
        refine ⟨⟨dval, hd_lt⟩, ?_⟩
        have hd_lt_k : dval < k_A := Nat.lt_of_lt_of_le hd_lt hs
        have hrot_step := rot_add_mod_eq r.isLt hd_lt_k u.isLt
        have hsum : (rot r).val + dval = k_A := by
          dsimp [dval]
          have := (rot r).isLt
          omega
        have hu_zero : (u.val + k_A - u.val) % k_A = 0 := by
          rw [Nat.add_sub_cancel_left, Nat.mod_self]
        rw [hsum, Nat.mod_self, ← hu_zero] at hrot_step
        exact rot_inj_of_lt (Nat.mod_lt _ hk) u.isLt u.isLt hrot_step
      exact hu h_u_mem
    let S : Finset ℕ := Δ.image fun r ↦ (rot r).val
    have hS_card : S.card = Δ.card := by
      rw [Finset.card_image_of_injective]
      intro r₁ r₂ h
      exact hrot_inj (Fin.ext h)
    have hS_ne : S.Nonempty := hΔ.image _
    let I_nat : Finset ℕ := S.biUnion fun a ↦ Finset.Icc a (a + s)
    have hI_bound : s + Δ.card ≤ I_nat.card := by
      rw [← hS_card]
      exact card_biUnion_Icc_ge s S.card S rfl hS_ne
    let emb : ℕ → Fin k_A := fun x ↦ ⟨x % k_A, Nat.mod_lt _ hk⟩
    have h_img_sub : I_nat.image emb ⊆ U.image rot := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_biUnion.mp hx with ⟨a, haS, hx_icc⟩
      rcases Finset.mem_image.mp haS with ⟨r, hrΔ, rfl⟩
      have hwrap := h_no_wrap r hrΔ
      rcases Finset.mem_Icc.mp hx_icc with ⟨hlo, hhi⟩
      have hx_lt_k : x < k_A := by omega
      let dval := x - (rot r).val
      have hd_lt : dval < windowWeight s := by
        rw [windowWeight]
        omega
      have hd_lt_k : dval < k_A := Nat.lt_of_lt_of_le hd_lt hs
      have hq_mem : (⟨(r.val + dval) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) ∈ U := by
        apply Finset.mem_biUnion.mpr ⟨r, hrΔ, ?_⟩
        rw [mem_supportWindow_iff]
        exact ⟨⟨dval, hd_lt⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨⟨(r.val + dval) % k_A, Nat.mod_lt _ hk⟩, hq_mem, ?_⟩
      ext
      dsimp [emb, rot]
      rw [rot_add_mod_eq r.isLt hd_lt_k u.isLt]
      have h_eq_x : (rot r).val + dval = x := by omega
      rw [h_eq_x]
    have h_emb_inj : Set.InjOn emb ↑I_nat := by
      intro x₁ hx₁ x₂ hx₂ h
      rcases Finset.mem_biUnion.mp hx₁ with ⟨a₁, ha₁, hx₁_icc⟩
      rcases Finset.mem_image.mp ha₁ with ⟨r₁, hr₁, rfl⟩
      have hw₁ := h_no_wrap r₁ hr₁
      have hx₁_lt : x₁ < k_A := by
        have := (Finset.mem_Icc.mp hx₁_icc).2
        omega
      rcases Finset.mem_biUnion.mp hx₂ with ⟨a₂, ha₂, hx₂_icc⟩
      rcases Finset.mem_image.mp ha₂ with ⟨r₂, hr₂, rfl⟩
      have hw₂ := h_no_wrap r₂ hr₂
      have hx₂_lt : x₂ < k_A := by
        have := (Finset.mem_Icc.mp hx₂_icc).2
        omega
      have hval : x₁ % k_A = x₂ % k_A := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt hx₁_lt, Nat.mod_eq_of_lt hx₂_lt] at hval
      exact hval
    have h_card_img : (I_nat.image emb).card = I_nat.card :=
      Finset.card_image_of_injOn h_emb_inj
    have h_card_rot : (U.image rot).card = U.card :=
      Finset.card_image_of_injective U hrot_inj
    have h_le_U : I_nat.card ≤ U.card := by
      rw [← h_card_img, ← h_card_rot]
      exact Finset.card_le_card h_img_sub
    have h_min : min (windowWeight s + Δ.card - 1) k_A ≤ windowWeight s + Δ.card - 1 :=
      min_le_left _ _
    rw [windowWeight] at h_min ⊢
    omega

/-- Helper: any `i < k_A + s` with `i % k_A = r` (`r < k_A`) equals either `r` or `k_A + r`,
and equals `r` whenever `s ≤ r`. -/
private lemma nat_eq_r_or_k_add_r {i r k_A s : ℕ} (hs : s < k_A) (hi : i < k_A + s)
    (hmod : i % k_A = r) :
    (r < s → i = r ∨ i = k_A + r) ∧ (¬ r < s → i = r) := by
  by_cases hi_lt : i < k_A
  · have h_eq : i = r := by rwa [Nat.mod_eq_of_lt hi_lt] at hmod
    exact ⟨fun _ ↦ Or.inl h_eq, fun _ ↦ h_eq⟩
  · have h_sub : i - k_A < k_A := by omega
    have h_eq : i - k_A = r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h_sub] at hmod
      exact hmod
    exact ⟨fun _ ↦ Or.inr (by omega), fun hnot ↦ by omega⟩

/-- Fiber bound under modulo-$k_A$ projection for $s < k_A$: any subset
$B \subseteq \mathrm{Fin}\,(k_A + s)$ with residue image $\Delta = \pi(B)$
satisfies $\lvert B \rvert \le s + \lvert \Delta \rvert$. -/
private lemma card_le_s_add_card_residueImage {k_A s : ℕ} (hs : s < k_A)
    (B : Finset (Fin (k_A + s))) :
    B.card ≤ s + (B.image (clientResidue k_A s (Nat.zero_lt_of_lt hs))).card := by
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  let π := clientResidue k_A s hk
  let Δ := B.image π
  let Δ_low := Δ.filter fun r : Fin k_A ↦ r.val < s
  have h_fiber : ∀ r ∈ Δ, (B.filter fun i ↦ π i = r).card ≤ if r.val < s then 2 else 1 := by
    intro r _
    split_ifs with hr_lt
    · have h_sub : (B.filter fun i ↦ π i = r) ⊆
          {⟨r.val, Nat.lt_add_right s r.isLt⟩, ⟨k_A + r.val, by omega⟩} := by
        intro i hi
        have hmod : i.val % k_A = r.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
        have hcases := (nat_eq_r_or_k_add_r hs i.isLt hmod).1 hr_lt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hcases
      exact le_trans (Finset.card_le_card h_sub) Finset.card_le_two
    · have h_sub : (B.filter fun i ↦ π i = r) ⊆ {⟨r.val, Nat.lt_add_right s r.isLt⟩} := by
        intro i hi
        have hmod : i.val % k_A = r.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
        have heq := (nat_eq_r_or_k_add_r hs i.isLt hmod).2 hr_lt
        simp only [Finset.mem_singleton, Fin.ext_iff]
        exact heq
      exact le_trans (Finset.card_le_card h_sub) (by simp)
  have hB_decomp : B.card = ∑ r ∈ Δ, (B.filter fun i ↦ π i = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Δ]
      exact ⟨fun hi ↦ ⟨π i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have h_sum_le : ∑ r ∈ Δ, (B.filter fun i ↦ π i = r).card ≤ Δ.card + Δ_low.card := by
    calc
      ∑ r ∈ Δ, (B.filter fun i ↦ π i = r).card
        ≤ ∑ r ∈ Δ, (if r.val < s then 2 else 1) := Finset.sum_le_sum h_fiber
      _ = ∑ r ∈ Δ, (1 + if r.val < s then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> rfl
      _ = Δ.card + Δ_low.card := by
          have h_ind : (∑ x ∈ Δ, if x.val < s then 1 else 0) = Δ_low.card := by
            dsimp [Δ_low]
            induction Δ using Finset.induction_on with
            | empty => simp
            | insert a s' ha ih =>
              rw [Finset.sum_insert ha, Finset.filter_insert]
              split_ifs with hlt <;> simp [ha, ih]; omega
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h_ind]
          simp only [Nat.cast_id]
  have h_low_le : Δ_low.card ≤ s := by
    let embS : Fin s → Fin k_A := fun j ↦ ⟨j.val, Nat.lt_trans j.isLt hs⟩
    have h_sub : Δ_low ⊆ Finset.univ.image embS := by
      intro r hr
      have hr_lt : r.val < s := (Finset.mem_filter.mp hr).2
      exact Finset.mem_image.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    calc
      Δ_low.card ≤ (Finset.univ.image embS).card := Finset.card_le_card h_sub
      _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := Fintype.card_fin s
  change B.card ≤ s + Δ.card
  omega

/-- **Hall's marriage condition** (Theorem 1 proof): for any $k_A$ responding clients
$\mathcal{C} \subseteq \mathrm{Fin}\,(k_A + s)$ and any subset
$\bar{\mathcal{C}} \subseteq \mathcal{C}$, the combined support neighborhood
$\bigcup_{c \in \bar{\mathcal{C}}} T_c$ contains at least $\lvert \bar{\mathcal{C}} \rvert$
block-column indices. -/
theorem hall_cond_kA_clients {k_A s : ℕ} (hs : s < k_A) (𝒞 : Finset (Fin (k_A + s)))
    (h𝒞 : 𝒞.card = k_A) (C_sub : Finset 𝒞) :
    C_sub.card ≤
      (C_sub.biUnion fun c : 𝒞 ↦ supportWindow k_A s (Nat.zero_lt_of_lt hs) c.1).card := by
  by_cases h_empty : C_sub = ∅
  · simp [h_empty]
  · have hC_ne : C_sub.Nonempty := Finset.nonempty_iff_ne_empty.mpr h_empty
    have hk : 0 < k_A := Nat.zero_lt_of_lt hs
    let B : Finset (Fin (k_A + s)) := C_sub.image Subtype.val
    have hB_card : B.card = C_sub.card :=
      Finset.card_image_of_injective C_sub Subtype.val_injective
    have hB_le_k : B.card ≤ k_A := by
      have hB_sub : B ⊆ 𝒞 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        exact c.2
      calc
        B.card ≤ 𝒞.card := Finset.card_le_card hB_sub
        _ = k_A := h𝒞
    let π := clientResidue k_A s hk
    let Δ := B.image π
    have hΔ_ne : Δ.Nonempty := (hC_ne.image Subtype.val).image π
    have hB_fiber := card_le_s_add_card_residueImage hs B
    have h_union_eq : (C_sub.biUnion fun c : 𝒞 ↦ supportWindow k_A s hk c.1) =
        Δ.biUnion fun r : Fin k_A ↦ supportWindow k_A s hk ⟨r.val, Nat.lt_add_right s r.isLt⟩ := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_image, B, Δ, π]
      constructor
      · rintro ⟨c, hc, hq⟩
        refine ⟨clientResidue k_A s hk c.1, ⟨c.1, ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
        rwa [← supportWindow_eq_of_mod_eq (Nat.mod_mod _ _).symm]
      · rintro ⟨r, ⟨i, ⟨c, hc, rfl⟩, rfl⟩, hq⟩
        refine ⟨c, hc, ?_⟩
        have hmod : c.1.val % k_A = (⟨(clientResidue k_A s hk c.1).val,
            Nat.lt_add_right s (clientResidue k_A s hk c.1).isLt⟩ : Fin (k_A + s)).val % k_A := by
          dsimp [clientResidue]
          exact (Nat.mod_mod _ _).symm
        rwa [supportWindow_eq_of_mod_eq hmod]
    rw [h_union_eq, ← hB_card]
    have h_cyc := card_biUnion_supportWindow_ge hs Δ hΔ_ne
    rw [windowWeight] at h_cyc
    have h_fiber' : B.card ≤ s + Δ.card := hB_fiber
    omega

/-- **Existence of a perfect matching** (Theorem 1 proof): for any $k_A$ responding clients
$\mathcal{C} \subseteq \mathrm{Fin}\,(k_A + s)$, there exists a bijection
$\sigma : \mathcal{C} \simeq \mathrm{Fin}\,k_A$ assigning each client $c \in \mathcal{C}$ to a
block-column $\sigma(c) \in T_c$ participating in its coded submatrix. -/
theorem exists_bijective_matching_kA_clients {k_A s : ℕ} (hs : s < k_A)
    (𝒞 : Finset (Fin (k_A + s))) (h𝒞 : 𝒞.card = k_A) :
    ∃ σ : 𝒞 ≃ Fin k_A, ∀ c : 𝒞, σ c ∈ supportWindow k_A s (Nat.zero_lt_of_lt hs) c.1 := by
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun c : 𝒞 ↦ supportWindow k_A s hk c.1).mp (hall_cond_kA_clients hs 𝒞 h𝒞)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [h𝒞]⟩
  exact ⟨Equiv.ofBijective f hf_bij, hf_mem⟩

/-- The literal off-by-one support set
$T_i^{\mathrm{lit}} = \{i+1, \dots, i + \omega_A - 1\} \pmod{k_A}$
printed in Algorithm 1 line 4 (`icassp_sub_edited.tex:260`), which omits $i$. -/
@[expose] def literalSupportWindow (k_A s : ℕ) (hk : 0 < k_A) (i : Fin (k_A + s)) :
    Finset (Fin k_A) :=
  (Finset.Icc 1 s).image fun d ↦ ⟨(i.val + d) % k_A, Nat.mod_lt _ hk⟩

/-- Under the literal off-by-one formula, `s = 0` yields empty support windows for all clients. -/
theorem literalSupportWindow_empty_when_s_zero (k_A : ℕ) (hk : 0 < k_A) (i : Fin (k_A + 0)) :
    literalSupportWindow k_A 0 hk i = ∅ := by
  simp [literalSupportWindow]

/-- **Counterexample to Algorithm 1 line 4 (`icassp_sub_edited.tex:260`)**: for $k_A = 2$ active
clients and $s = 1$ passive client ($\omega_A = 2$), taking $\mathcal{C} = \{W_0, W_2\}$ gives
$\lvert \mathcal{C} \rvert = 2$ while $\lvert T_0^{\mathrm{lit}} \cup T_2^{\mathrm{lit}} \rvert =
\lvert \{1\} \rvert = 1 < 2$, violating Hall's marriage condition. -/
theorem literalSupportWindow_hall_fails_example :
    ∃ (𝒞 : Finset (Fin (2 + 1))) (C_sub : Finset 𝒞),
      𝒞.card = 2 ∧
      (C_sub.biUnion fun c : 𝒞 ↦ literalSupportWindow 2 1 (by omega) c.1).card < C_sub.card := by
  let 𝒞 : Finset (Fin 3) := {0, 2}
  have h𝒞 : 𝒞.card = 2 := by decide
  refine ⟨𝒞, Finset.univ, h𝒞, ?_⟩
  have h_eq : (Finset.univ.biUnion fun c : 𝒞 ↦ literalSupportWindow 2 1 (by omega) c.1) =
      ({1} : Finset (Fin 2)) := by
    ext x
    fin_cases x <;> decide
  have h_card : (Finset.univ : Finset 𝒞).card = 2 := by
    simp [h𝒞]
  rw [h_eq, Finset.card_singleton, h_card]
  omega

end Papers.arxiv_2302_12305
