module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2309_07956.TwistedPurity

/-!
# Recursive Extended Wick's Rule, Slater Determinant Rule, and Connected Amplitudes

This module formalizes the recursive extended Wick's rule for excitation amplitudes of states in
the correlated fermionic classes $\mathcal{G}_k$, the classical Slater determinant amplitude rule
for $\mathcal{G}_1$, and connected excitation amplitudes $v^{(c)}_{P, Q}$ from *Classifying
fermionic states via many-body correlation measures* (`arXiv:2309.07956v1`). All results are
proved under standard Lean axioms.

## Main declarations

* `initialModes`, `card_initialModes`, `initialModes_lt_compl`,
  `disjoint_initialModes_of_subset_compl`, `initialModes_lt_of_subset_compl`,
  `excitation_eq_sdiff_union`, `card_excitation_add`, `apply_excitation_eq_zero_of_card_ne`: the
  standard initial reference occupation set $G = \{0, \dots, n - 1\} \subseteq \mathrm{Fin}\,l$
  and excitation cardinality balance on the $n$-particle sector.
* `inCorrelatedClass_pred_card`, `wick_sdiff_base_eq`, `wick_union_eq`, `wick_sdiff_eq`,
  `wick_sign_restructure`: reduction to $|P| = |Q| = k + 1$, parametrization of
  $R \subseteq B \setminus A$, and the shuffle-sign restructuring identity.
* `pluckerComponent_wick_eq_sum`, `wick_tilde_sum_eq_zero`, `wick_tilde_mul_eq_sum`,
  `wick_tilde_div_eq_sum`: pinned-mode ($p_0 \in P$) excitation recursion identities.
* `wick_recursion_mul_card_eq`, `wick_ssubsets_sum_card_eq`, `wick_recursion_mul`,
  `wick_recursion_card_eq`, `wick_recursion`, `wick_recursion_mul_initialModes`,
  `wick_recursion_initialModes`: polynomial (division-free) and normalized forms of the recursive
  extended Wick's rule both for general ordered pairs $G < Q$ and specialized to
  $G = \mathrm{initialModes}\,l\,n$.
* `singleExcitationMatrix`, `slater_wick_det`, `slater_wick_det_initialModes`: the Slater
  determinant Wick rule for $\ket{v} \in \mathcal{G}_1$.
* `connectedAmplitude`, `connectedAmplitude_card_one`, `connectedAmplitude_empty`,
  `connectedAmplitude_eq_sub_sum_card_eq`, `div_eq_connectedAmplitude_add_sum_card_eq`,
  `connectedAmplitude_eq_zero_of_inCorrelatedClass`,
  `connectedAmplitude_initialModes_eq_zero_of_inCorrelatedClass`: connected excitation amplitudes
  $v^{(c)}_{P, Q}$ and their vanishing for $|P| = |Q| > k$ on $\mathcal{G}_k$.
* `slaterWitnessOrdered`, `slaterWitnessOrdered_nonvacuous`, `slaterWitnessInterleaved`,
  `wick_recursion_fails_without_order`: normalized non-basis Slater witnesses demonstrating joint
  intended-domain non-vacuity and necessity of the ordering hypothesis $G < Q$.

## Source correspondence

* Main text Eq. (16) (`\label{eq:1_amplitude_Wick}`, lines 272–275): `singleExcitationMatrix`,
  `slater_wick_det`, `slater_wick_det_initialModes`.
* Main text Eqs. (17)–(18) (`\label{eq:hi_Plücker_components}`,
  lines 280–298) & Appendix G Theorem 1 (`\label{thm:gen_wick_iter}`, Eq. (67), lines 740–751):
  `wick_recursion_mul`, `wick_recursion`,
  `wick_recursion_mul_initialModes`, `wick_recursion_initialModes`.
* Appendix G proof steps (Eqs. (68)–(73), lines 752–816): `inCorrelatedClass_pred_card`,
  `wick_sdiff_base_eq`, `wick_union_eq`, `wick_sdiff_eq`, `wick_sign_restructure`,
  `pluckerComponent_wick_eq_sum`, `wick_tilde_sum_eq_zero`, `wick_tilde_mul_eq_sum`,
  `wick_tilde_div_eq_sum`.
* Appendix H Eq. (74) (`\label{eq:v_c_def}`, lines 822–830): `connectedAmplitude`,
  `connectedAmplitude_card_one`, `connectedAmplitude_empty`,
  `connectedAmplitude_eq_zero_of_inCorrelatedClass`,
  `connectedAmplitude_initialModes_eq_zero_of_inCorrelatedClass`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. Standard initial reference state and excitation set algebra -/

section InitialModesAndExcitations

/-- The standard initial reference occupation subset $\{0, \dots, n - 1\}$ in `Fin l`,
representing the first $n$ fermionic modes in 0-indexed mode labels. -/
def initialModes (l n : ℕ) : Finset (Fin l) :=
  Finset.univ.filter (fun i : Fin l ↦ (i : ℕ) < n)

theorem initialModes_def (l n : ℕ) :
    initialModes l n = Finset.univ.filter (fun i : Fin l ↦ (i : ℕ) < n) := by rfl

@[simp, grind =] theorem mem_initialModes {l n : ℕ} {i : Fin l} :
    i ∈ initialModes l n ↔ (i : ℕ) < n := by
  simp [initialModes_def]

theorem mem_sdiff_initialModes {l n : ℕ} {i : Fin l} :
    i ∈ (Finset.univ : Finset (Fin l)) \ initialModes l n ↔ n ≤ (i : ℕ) := by
  simp

@[simp] theorem initialModes_zero (l : ℕ) : initialModes l 0 = ∅ := by
  ext i; simp

theorem initialModes_self (l : ℕ) : initialModes l l = Finset.univ := by
  ext i; simp [i.isLt]

/-- When $n \le l$, `initialModes l n` has cardinality $n$. -/
theorem card_initialModes {l n : ℕ} (hn : n ≤ l) : (initialModes l n).card = n := by
  rw [initialModes_def]
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  exact Finset.card_bij (fun (j : Fin l) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)

/-- Every mode in `initialModes l n` is strictly less than every mode in its complement. -/
theorem initialModes_lt_compl {l n : ℕ} :
    ∀ g ∈ initialModes l n, ∀ q ∈ (Finset.univ : Finset (Fin l)) \ initialModes l n, g < q := by
  intro g hg q hq
  exact Fin.lt_def.mpr
    (Nat.lt_of_lt_of_le (mem_initialModes.mp hg) (mem_sdiff_initialModes.mp hq))

/-- Any subset $Q \subseteq \mathrm{univ} \setminus \mathrm{initialModes}\,l\,n$ is disjoint from
`initialModes l n`. -/
theorem disjoint_initialModes_of_subset_compl {l n : ℕ} {Q : Finset (Fin l)}
    (hQ : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n) :
    Disjoint (initialModes l n) Q :=
  Disjoint.mono_right hQ Finset.disjoint_sdiff

/-- Every mode in `initialModes l n` lies strictly below every mode of any
$Q \subseteq \mathrm{univ} \setminus \mathrm{initialModes}\,l\,n$. -/
theorem initialModes_lt_of_subset_compl {l n : ℕ} {Q : Finset (Fin l)}
    (hQ : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n) :
    ∀ g ∈ initialModes l n, ∀ q ∈ Q, g < q :=
  fun g hg q hq ↦ initialModes_lt_compl g hg q (hQ hq)

private lemma disjoint_of_forall_lt {ι : Type*} [LinearOrder ι] {G Q : Finset ι}
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) : Disjoint G Q :=
  Finset.disjoint_left.mpr fun x hxG hxQ ↦ lt_irrefl x (hlt x hxG x hxQ)

/-- When $P$ and $Q$ are disjoint, $(G \cup Q) \setminus P = (G \setminus P) \cup Q$. -/
theorem excitation_eq_sdiff_union {ι : Type*} [DecidableEq ι] {G P Q : Finset ι}
    (hPQ : Disjoint P Q) : (G ∪ Q) \ P = (G \ P) ∪ Q := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  have hxQ : x ∈ Q → x ∉ P := fun hx ↦ Finset.disjoint_right.mp hPQ hx
  tauto

/-- Cardinality balance for an excitation $(G \cup Q) \setminus P$ when $P \subseteq G$ and
$G \cap Q = \varnothing$: $|(G \cup Q) \setminus P| + |P| = |G| + |Q|$. -/
theorem card_excitation_add {ι : Type*} [DecidableEq ι] {G P Q : Finset ι}
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) :
    ((G ∪ Q) \ P).card + P.card = G.card + Q.card := by
  rw [excitation_eq_sdiff_union (Disjoint.mono_left hPG hGQ),
    Finset.card_union_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hGQ),
    add_right_comm, Finset.card_sdiff_add_card_eq_card hPG]

/-- For an $n$-particle state $\ket{v}$ and reference set $G$ with $|G| = n$, any excitation
amplitude $v((G \cup Q) \setminus P)$ with $P \subseteq G$, $G \cap Q = \varnothing$, and
$|P| \neq |Q|$ vanishes. -/
theorem apply_excitation_eq_zero_of_card_ne {l n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : IsNParticleState n v) (hG : G.card = n) (hPG : P ⊆ G) (hGQ : Disjoint G Q)
    (hne : P.card ≠ Q.card) : v ((G ∪ Q) \ P) = 0 := by
  by_contra hnz
  have hc := (isNParticleState_iff n v).mp hv ((G ∪ Q) \ P) hnz
  have hbal := card_excitation_add hPG hGQ
  omega

end InitialModesAndExcitations

/-! ### 2. Pinned-mode set algebra and shuffle-sign restructuring -/

section PinnedModeLemmas

private lemma neg_one_pow_mul_self_int (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_mul_pred (m : ℕ) : (-1 : ℤ) ^ (m * (m - 1)) = 1 := by
  rcases m with _ | d
  · simp
  · simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) * (r + r) = 2 * ((2 * r + 1) * r) by ring,
        pow_mul, neg_one_sq, one_pow]
    · rw [show (2 * r + 1 + 1) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) by ring,
        pow_mul, neg_one_sq, one_pow]

/-- Monotonicity reduction: if $\ket{v} \in \mathcal{G}_k$ and $k < |P|$, then
$\ket{v} \in \mathcal{G}_{|P| - 1}$. -/
theorem inCorrelatedClass_pred_card {l k n : ℕ} {v : FockSpace l} {P : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hk : k < P.card) :
    InCorrelatedClass (P.card - 1) n v :=
  hv.mono (Nat.le_sub_one_of_lt hk)

/-- For $A = (G \setminus P) \cup \{p_0\}$ and $B = (G \cup Q) \setminus \{p_0\}$ with
$p_0 \in P \subseteq G$ and $G \cap Q = \varnothing$, one has
$B \setminus A = (P \setminus \{p_0\}) \cup Q$. -/
theorem wick_sdiff_base_eq {ι : Type*} [DecidableEq ι] {G P Q : Finset ι} {p₀ : ι}
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) (hp₀ : p₀ ∈ P) :
    ((G ∪ Q) \ {p₀}) \ ((G \ P) ∪ {p₀}) = (P \ {p₀}) ∪ Q := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  have h1 : x ∈ P → x ∈ G := (hPG ·)
  have h2 : x ∈ G → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hGQ hx
  have h3 : x = p₀ → x ∈ P := fun h ↦ h ▸ hp₀
  tauto

/-- For $A = (G \setminus P) \cup \{p_0\}$ and $R = (P' \cup (Q \setminus Q')) \setminus \{p_0\}$
with $p_0 \in P' \subseteq P \subseteq G$ and $G \cap Q = \varnothing$,
$A \cup R = (G \cup (Q \setminus Q')) \setminus (P \setminus P')$. -/
theorem wick_union_eq {ι : Type*} [DecidableEq ι] {G P Q P' Q' : Finset ι} {p₀ : ι}
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) (hP'P : P' ⊆ P) (hp₀P' : p₀ ∈ P') (hQ'Q : Q' ⊆ Q) :
    ((G \ P) ∪ {p₀}) ∪ ((P' ∪ (Q \ Q')) \ {p₀}) = (G ∪ (Q \ Q')) \ (P \ P') := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
  have h1 : x ∈ P' → x ∈ P := (hP'P ·)
  have h2 : x ∈ P → x ∈ G := (hPG ·)
  have h3 : x ∈ Q' → x ∈ Q := (hQ'Q ·)
  have h4 : x ∈ G → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hGQ hx
  have h5 : x = p₀ → x ∈ P' := fun h ↦ h ▸ hp₀P'
  tauto

/-- For $B = (G \cup Q) \setminus \{p_0\}$ and $R = (P' \cup (Q \setminus Q')) \setminus \{p_0\}$
with $p_0 \in P' \subseteq P \subseteq G$, $Q' \subseteq Q$, and $G \cap Q = \varnothing$,
$B \setminus R = (G \cup Q') \setminus P'$. -/
theorem wick_sdiff_eq {ι : Type*} [DecidableEq ι] {G P Q P' Q' : Finset ι} {p₀ : ι}
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) (hP'P : P' ⊆ P) (hp₀P' : p₀ ∈ P') (hQ'Q : Q' ⊆ Q) :
    ((G ∪ Q) \ {p₀}) \ ((P' ∪ (Q \ Q')) \ {p₀}) = (G ∪ Q') \ P' := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  have h1 : x ∈ P' → x ∈ P := (hP'P ·)
  have h2 : x ∈ P → x ∈ G := (hPG ·)
  have h3 : x ∈ Q' → x ∈ Q := (hQ'Q ·)
  have h4 : x ∈ G → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hGQ hx
  have h5 : x = p₀ → x ∈ P' := fun h ↦ h ▸ hp₀P'
  tauto

/-- Shuffle-sign restructuring identity: for $P \subseteq G$, $G < Q$, $p_0 \in P' \subseteq P$,
$Q' \subseteq Q$, and $|P'| = |Q'|$, setting $A = (G \setminus P) \cup \{p_0\}$,
$B = (G \cup Q) \setminus \{p_0\}$, and $R = (P' \cup (Q \setminus Q')) \setminus \{p_0\}$,
$\sigma(A, R)\,\sigma(B \setminus R, R) = (-1)^{|P \setminus P'|}\,
\sigma(\{p_0\}, P \setminus \{p_0\})\,\sigma(P \setminus P', P')\,\sigma(Q', Q \setminus Q')$. -/
theorem wick_sign_restructure {ι : Type*} [LinearOrder ι] {G P Q P' Q' : Finset ι} {p₀ : ι}
    (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hP'P : P' ⊆ P) (hp₀P' : p₀ ∈ P')
    (hQ'Q : Q' ⊆ Q) (hcard : P'.card = Q'.card) :
    shuffleSign ((G \ P) ∪ {p₀}) ((P' ∪ (Q \ Q')) \ {p₀}) *
        shuffleSign (((G ∪ Q) \ {p₀}) \ ((P' ∪ (Q \ Q')) \ {p₀}))
          ((P' ∪ (Q \ Q')) \ {p₀}) =
      (-1 : ℤ) ^ (P \ P').card * shuffleSign {p₀} (P \ {p₀}) *
        shuffleSign (P \ P') P' * shuffleSign Q' (Q \ Q') := by
  have hGQ : Disjoint G Q := disjoint_of_forall_lt hlt
  have hp₀P : p₀ ∈ P := hP'P hp₀P'
  have hp₀G : p₀ ∈ G := hPG hp₀P
  have hP'G : P' ⊆ G := Finset.Subset.trans hP'P hPG
  rw [wick_sdiff_eq hPG hGQ hP'P hp₀P' hQ'Q,
    excitation_eq_sdiff_union (Disjoint.mono hP'G hQ'Q hGQ)]
  have hR : (P' ∪ (Q \ Q')) \ {p₀} = (P' \ {p₀}) ∪ (Q \ Q') := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    have : x ∈ Q → x ≠ p₀ := fun hxQ h ↦ Finset.disjoint_left.mp hGQ hp₀G (h ▸ hxQ)
    tauto
  rw [hR]
  let P₁ := P' \ {p₀}
  let Pbar := P \ P'
  let Qbar := Q \ Q'
  have hP₁G : P₁ ⊆ G := Finset.Subset.trans Finset.sdiff_subset hP'G
  have hAG : (G \ P) ∪ {p₀} ⊆ G :=
    Finset.union_subset Finset.sdiff_subset (Finset.singleton_subset_iff.mpr hp₀G)
  have hd_P₁_Qbar : Disjoint P₁ Qbar := Disjoint.mono hP₁G Finset.sdiff_subset hGQ
  have hd_GP'_Q' : Disjoint (G \ P') Q' := Disjoint.mono Finset.sdiff_subset hQ'Q hGQ
  have hd_Q'_P₁ : Disjoint Q' P₁ := Disjoint.mono hQ'Q hP₁G hGQ.symm
  have hd_GP_p₀ : Disjoint (G \ P) {p₀} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hp₀P
  have hd_GP_Pbar : Disjoint (G \ P) Pbar :=
    Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
  have hd_p₀_Pbar : Disjoint ({p₀} : Finset ι) Pbar :=
    Finset.disjoint_singleton_left.mpr fun h ↦ (Finset.mem_sdiff.mp h).2 hp₀P'
  have hd_Pbar_P₁ : Disjoint Pbar P₁ :=
    Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
  have hd_p₀_P₁ : Disjoint ({p₀} : Finset ι) P₁ :=
    Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self p₀)
  have hGP' : G \ P' = (G \ P) ∪ Pbar := by
    ext x; simp only [Pbar, Finset.mem_sdiff, Finset.mem_union]
    have : x ∈ P → x ∈ G := (hPG ·); tauto
  have hPsdiff : P \ {p₀} = Pbar ∪ P₁ := by
    ext x; simp only [Pbar, P₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    have : x ∈ P' → x ∈ P := (hP'P ·)
    have : x = p₀ → x ∈ P' := fun h ↦ h ▸ hp₀P'; tauto
  have hP'eq : P' = {p₀} ∪ P₁ := by
    ext x; simp only [P₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    have : x = p₀ → x ∈ P' := fun h ↦ h ▸ hp₀P'; tauto
  have hs_A_Qbar : shuffleSign ((G \ P) ∪ {p₀}) Qbar = 1 :=
    shuffleSign_eq_one_of_lt fun g hg q hq ↦ hlt g (hAG hg) q (Finset.sdiff_subset hq)
  have hs_GP'_Qbar : shuffleSign (G \ P') Qbar = 1 :=
    shuffleSign_eq_one_of_lt fun g hg q hq ↦
      hlt g (Finset.sdiff_subset hg) q (Finset.sdiff_subset hq)
  have hs_P₁_Q' : shuffleSign P₁ Q' = 1 :=
    shuffleSign_eq_one_of_lt fun g hg q hq ↦ hlt g (hP₁G hg) q (hQ'Q hq)
  have hs_Q'_P₁ : shuffleSign Q' P₁ = 1 := by
    have hc₁ : P₁.card = Q'.card - 1 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp₀P')
      rw [Finset.card_singleton, hcard] at hc
      dsimp only [P₁]; omega
    rw [shuffleSign_comm hd_Q'_P₁, hs_P₁_Q', mul_one, hc₁, neg_one_pow_mul_pred]
  have hLHS : shuffleSign ((G \ P) ∪ {p₀}) (P₁ ∪ Qbar) *
      shuffleSign ((G \ P') ∪ Q') (P₁ ∪ Qbar) =
      shuffleSign Pbar P₁ * shuffleSign {p₀} P₁ * shuffleSign Q' Qbar := by
    rw [shuffleSign_union_right _ hd_P₁_Qbar, hs_A_Qbar, mul_one,
      shuffleSign_union_left hd_GP_p₀ P₁,
      shuffleSign_union_left hd_GP'_Q' (P₁ ∪ Qbar),
      shuffleSign_union_right (G \ P') hd_P₁_Qbar,
      shuffleSign_union_right Q' hd_P₁_Qbar,
      hs_GP'_Qbar, hs_Q'_P₁, mul_one, one_mul, hGP',
      shuffleSign_union_left hd_GP_Pbar P₁]
    calc _ = (shuffleSign (G \ P) P₁ * shuffleSign (G \ P) P₁) *
          (shuffleSign Pbar P₁ * shuffleSign {p₀} P₁ * shuffleSign Q' Qbar) := by ring
      _ = _ := by rw [shuffleSign_mul_self, one_mul]
  have hRHS : (-1 : ℤ) ^ Pbar.card * shuffleSign {p₀} (P \ {p₀}) *
      shuffleSign Pbar P' * shuffleSign Q' Qbar =
      shuffleSign Pbar P₁ * shuffleSign {p₀} P₁ * shuffleSign Q' Qbar := by
    rw [hPsdiff, shuffleSign_union_right {p₀} hd_Pbar_P₁,
      shuffleSign_comm hd_p₀_Pbar, Finset.card_singleton, one_mul,
      hP'eq, shuffleSign_union_right Pbar hd_p₀_P₁]
    calc _ = ((-1 : ℤ) ^ Pbar.card * (-1 : ℤ) ^ Pbar.card) *
          (shuffleSign Pbar {p₀} * shuffleSign Pbar {p₀}) *
          (shuffleSign Pbar P₁ * shuffleSign {p₀} P₁ * shuffleSign Q' Qbar) := by ring
      _ = _ := by rw [neg_one_pow_mul_self_int, shuffleSign_mul_self, one_mul, one_mul]
  exact hLHS.trans hRHS.symm

/-- Exact expansion of the $(A, B)$ Plücker component with $A = (G \setminus P) \cup \{p_0\}$
and $B = (G \cup Q) \setminus \{p_0\}$ when $|Q| = k + 1$ and $G < Q$. -/
theorem pluckerComponent_wick_eq_sum {l k : ℕ} (v : FockSpace l)
    {G P Q : Finset (Fin l)} {p₀ : Fin l}
    (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hQ : Q.card = k + 1) (hp₀ : p₀ ∈ P) :
    pluckerComponent k v ((G \ P) ∪ {p₀}) ((G ∪ Q) \ {p₀}) =
      (shuffleSign {p₀} (P \ {p₀}) : ℂ) *
        ∑ P' ∈ P.powerset.filter (p₀ ∈ ·),
          ∑ Q' ∈ Q.powerset.filter (fun Q' ↦ P'.card = Q'.card),
            ((-1 : ℤ) ^ (P \ P').card : ℂ) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              v ((G ∪ (Q \ Q')) \ (P \ P')) * v ((G ∪ Q') \ P') := by
  have hGQ : Disjoint G Q := disjoint_of_forall_lt hlt
  have hPQ : Disjoint P Q := Disjoint.mono_left hPG hGQ
  rw [pluckerComponent_def, wick_sdiff_base_eq hPG hGQ hp₀]
  let S := (P.powerset ×ˢ Q.powerset).filter (fun pq ↦ p₀ ∈ pq.1 ∧ pq.1.card = pq.2.card)
  have hR_props : ∀ R ∈ ((P \ {p₀}) ∪ Q).powersetCard k,
      p₀ ∉ R ∧ ((R ∩ P) ∪ {p₀}).card = (Q \ R).card := by
    intro R hR
    obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
    have hp₀R : p₀ ∉ R := fun h ↦ by
      rcases Finset.mem_union.mp (hRsub h) with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self p₀)
      · exact Finset.disjoint_left.mp hPQ hp₀ h2
    have hRdecomp : R = (R ∩ P) ∪ (R ∩ Q) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun hx ↦ ?_, by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
      rcases Finset.mem_union.mp (hRsub hx) with hxP | hxQ
      · exact Or.inl ⟨hx, Finset.sdiff_subset hxP⟩
      · exact Or.inr ⟨hx, hxQ⟩
    have hcR : (R ∩ P).card + (R ∩ Q).card = k := by
      rw [← Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hPQ),
        ← hRdecomp, hRcard]
    have hcP' : ((R ∩ P) ∪ {p₀}).card = (R ∩ P).card + 1 := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_right.mpr fun h ↦ hp₀R (Finset.mem_of_mem_inter_left h)),
        Finset.card_singleton]
    have hQR : Q \ R = Q \ (R ∩ Q) := by ext x; simp
    have hcQ' : (Q \ R).card + (R ∩ Q).card = k + 1 := by
      rw [hQR, Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right, hQ]
    exact ⟨hp₀R, by omega⟩
  have hbij :
      (∑ R ∈ ((P \ {p₀}) ∪ Q).powersetCard k,
        (shuffleSign ((G \ P) ∪ {p₀}) R : ℂ) *
          (shuffleSign (((G ∪ Q) \ {p₀}) \ R) R : ℂ) *
          v (((G \ P) ∪ {p₀}) ∪ R) * v (((G ∪ Q) \ {p₀}) \ R)) =
      ∑ pq ∈ S,
        (shuffleSign {p₀} (P \ {p₀}) : ℂ) *
          (((-1 : ℤ) ^ (P \ pq.1).card : ℂ) *
            (shuffleSign (P \ pq.1) pq.1 : ℂ) * (shuffleSign pq.2 (Q \ pq.2) : ℂ) *
            v ((G ∪ (Q \ pq.2)) \ (P \ pq.1)) * v ((G ∪ pq.2) \ pq.1)) := by
    refine Finset.sum_bij (fun R _ ↦ ((R ∩ P) ∪ {p₀}, Q \ R)) ?_ ?_ ?_ ?_
    · intro R hR
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset Finset.inter_subset_right (Finset.singleton_subset_iff.mpr hp₀)),
        Finset.mem_powerset.mpr Finset.sdiff_subset⟩,
        Finset.mem_union_right _ (Finset.mem_singleton_self p₀), (hR_props R hR).2⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hp₀R₁ := (hR_props R₁ hR₁).1
      have hp₀R₂ := (hR_props R₂ hR₂).1
      have hP12 : R₁ ∩ P = R₂ ∩ P := by
        have hs := congrArg (· \ {p₀}) h1
        rw [Finset.union_sdiff_cancel_right
            (Finset.disjoint_singleton_right.mpr fun h ↦ hp₀R₁ (Finset.mem_of_mem_inter_left h)),
          Finset.union_sdiff_cancel_right
            (Finset.disjoint_singleton_right.mpr fun h ↦ hp₀R₂ (Finset.mem_of_mem_inter_left h))]
          at hs
        exact hs
      have hQ12 : R₁ ∩ Q = R₂ ∩ Q := by
        ext x; simp only [Finset.mem_inter]
        have hx2 := Finset.ext_iff.mp h2 x
        simp only [Finset.mem_sdiff] at hx2; tauto
      ext x
      have hxR₁ := (Finset.mem_powersetCard.mp hR₁).1
      have hxR₂ := (Finset.mem_powersetCard.mp hR₂).1
      have hp : x ∈ R₁ ∧ x ∈ P ↔ x ∈ R₂ ∧ x ∈ P := by
        simpa [Finset.mem_inter] using Finset.ext_iff.mp hP12 x
      have hq : x ∈ R₁ ∧ x ∈ Q ↔ x ∈ R₂ ∧ x ∈ Q := by
        simpa [Finset.mem_inter] using Finset.ext_iff.mp hQ12 x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases Finset.mem_union.mp (hxR₁ hx) with hxP | hxQ
        · exact (hp.mp ⟨hx, Finset.sdiff_subset hxP⟩).1
        · exact (hq.mp ⟨hx, hxQ⟩).1
      · rcases Finset.mem_union.mp (hxR₂ hx) with hxP | hxQ
        · exact (hp.mpr ⟨hx, Finset.sdiff_subset hxP⟩).1
        · exact (hq.mpr ⟨hx, hxQ⟩).1
    · rintro ⟨P', Q'⟩ hpq
      obtain ⟨hpq_mem, hp₀P', hcard⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hP'P, hQ'Q⟩ := Finset.mem_product.mp hpq_mem
      dsimp only at hp₀P' hcard hP'P hQ'Q
      rw [Finset.mem_powerset] at hP'P hQ'Q
      let R := (P' ∪ (Q \ Q')) \ {p₀}
      have hR_eq : R = (P' \ {p₀}) ∪ (Q \ Q') := by
        ext x; simp only [R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        have : x ∈ Q → x ≠ p₀ := fun hxQ h ↦ Finset.disjoint_left.mp hPQ hp₀ (h ▸ hxQ)
        tauto
      refine ⟨R, ?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · rw [hR_eq]
          exact Finset.union_subset_union (Finset.sdiff_subset_sdiff hP'P (Finset.Subset.refl _))
            Finset.sdiff_subset
        · have hd : Disjoint (P' \ {p₀}) (Q \ Q') :=
            Disjoint.mono (Finset.Subset.trans Finset.sdiff_subset hP'P) Finset.sdiff_subset hPQ
          have hc1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp₀P')
          have hc2 := Finset.card_sdiff_add_card_eq_card hQ'Q
          have hle : Q'.card ≤ k + 1 := hQ ▸ Finset.card_le_card hQ'Q
          rw [Finset.card_singleton] at hc1
          rw [hR_eq, Finset.card_union_of_disjoint hd]; omega
      · apply Prod.ext
        · ext x
          simp only [hR_eq, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_singleton]
          have h1 : x ∈ P' → x ∈ P := (hP'P ·)
          have h2 : x ∈ P → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hPQ hx
          have h3 : x = p₀ → x ∈ P' := fun h ↦ h ▸ hp₀P'; tauto
        · ext x
          simp only [hR_eq, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          have h1 : x ∈ P' → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hPQ (hP'P hx)
          have h2 : x ∈ Q' → x ∈ Q := (hQ'Q ·); tauto
    · intro R hR
      obtain ⟨hRsub, _⟩ := Finset.mem_powersetCard.mp hR
      let P' := (R ∩ P) ∪ {p₀}
      let Q' := Q \ R
      have hP'P : P' ⊆ P :=
        Finset.union_subset Finset.inter_subset_right (Finset.singleton_subset_iff.mpr hp₀)
      have hp₀P' : p₀ ∈ P' := Finset.mem_union_right _ (Finset.mem_singleton_self p₀)
      have hQ'Q : Q' ⊆ Q := Finset.sdiff_subset
      have hR_rep : (P' ∪ (Q \ Q')) \ {p₀} = R := by
        ext x
        simp only [P', Q', Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
          Finset.mem_singleton]
        have hxR : x ∈ R → (x ∈ P ∧ x ≠ p₀) ∨ x ∈ Q := fun hx ↦ by
          simpa [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] using hRsub hx
        have hp₀Q : x = p₀ → x ∉ Q := fun h ↦ h ▸ Finset.disjoint_left.mp hPQ hp₀
        tauto
      have hsign := wick_sign_restructure hPG hlt hP'P hp₀P' hQ'Q (hR_props R hR).2
      have hu := wick_union_eq hPG hGQ hP'P hp₀P' hQ'Q
      have hs := wick_sdiff_eq hPG hGQ hP'P hp₀P' hQ'Q
      rw [hR_rep] at hsign hu hs
      have hsignC : (shuffleSign ((G \ P) ∪ {p₀}) R : ℂ) *
          (shuffleSign (((G ∪ Q) \ {p₀}) \ R) R : ℂ) =
          ((-1 : ℤ) ^ (P \ P').card : ℂ) * (shuffleSign {p₀} (P \ {p₀}) : ℂ) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) := by
        exact_mod_cast hsign
      rw [hsignC, hu, hs]; ring
  rw [hbij, ← Finset.mul_sum]
  congr 1
  simp only [S, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun P' _ ↦ ?_
  by_cases hp : p₀ ∈ P' <;> simp [hp]

/-- Pinned-mode homogeneous identity: for $\ket{v} \in \mathcal{G}_k$, $P \subseteq G$, $G < Q$,
$|P| = |Q| > k$, and $p_0 \in P$, the signed sum over all $P' \subseteq P$ ($p_0 \in P'$) and
$Q' \subseteq Q$ ($|P'| = |Q'|$) vanishes. -/
theorem wick_tilde_sum_eq_zero {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {p₀ : Fin l} (hv : InCorrelatedClass k n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hp₀ : p₀ ∈ P) :
    ∑ P' ∈ P.powerset.filter (p₀ ∈ ·),
      ∑ Q' ∈ Q.powerset.filter (fun Q' ↦ P'.card = Q'.card),
        ((-1 : ℤ) ^ (P \ P').card : ℂ) *
          (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
          v ((G ∪ (Q \ Q')) \ (P \ P')) * v ((G ∪ Q') \ P') = 0 := by
  have hv' : InCorrelatedClass (P.card - 1) n v := inCorrelatedClass_pred_card hv hk
  have hQ : Q.card = (P.card - 1) + 1 :=
    hPQ.symm.trans (Nat.sub_add_cancel (by omega)).symm
  have h0 : pluckerComponent (P.card - 1) v ((G \ P) ∪ {p₀}) ((G ∪ Q) \ {p₀}) = 0 :=
    ((inCorrelatedClass_iff_pluckerComponent _ _ _).mp hv').2 _ _
  rw [pluckerComponent_wick_eq_sum v hPG hlt hQ hp₀, mul_eq_zero] at h0
  have hne : (shuffleSign {p₀} (P \ {p₀}) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (shuffleSign_ne_zero _ _)
  exact h0.resolve_left hne

/-- Pinned-mode division-free recursion identity: separating out $(P', Q') = (P, Q)$ from
`wick_tilde_sum_eq_zero` expresses $v(G)\,v((G \cup Q) \setminus P)$ as a proper-subset sum. -/
theorem wick_tilde_mul_eq_sum {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {p₀ : Fin l} (hv : InCorrelatedClass k n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hp₀ : p₀ ∈ P) :
    v G * v ((G ∪ Q) \ P) =
      ∑ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
        ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) := by
  have hzero := wick_tilde_sum_eq_zero hv hPG hlt hPQ hk hp₀
  have hPP : P ∈ P.powerset.filter (p₀ ∈ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, hp₀⟩
  rw [← Finset.add_sum_erase _ _ hPP] at hzero
  have heraseP : (P.powerset.filter (p₀ ∈ ·)).erase P = P.ssubsets.filter (p₀ ∈ ·) := by
    ext P'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, Finset.mem_ssubsets,
      Finset.ssubset_def]
    exact ⟨fun ⟨hne, hsub, hp⟩ ↦ ⟨⟨hsub, fun h ↦ hne (Finset.Subset.antisymm hsub h)⟩, hp⟩,
      fun ⟨⟨hsub, hne⟩, hp⟩ ↦ ⟨fun h ↦ hne (h ▸ Finset.Subset.refl P), hsub, hp⟩⟩
  have hQQ : Q.powerset.filter (fun Q' ↦ P.card = Q'.card) = {Q} := by
    ext Q'
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by omega), fun h ↦ ?_⟩
    rw [h]; exact ⟨Finset.Subset.refl Q, hPQ⟩
  rw [heraseP, hQQ, Finset.sum_singleton] at hzero
  simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, Int.cast_one, one_mul,
    shuffleSign_empty_left, shuffleSign_empty_right, Finset.union_empty, Finset.sdiff_empty]
    at hzero
  have hsubQ : ∀ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
      Q.powerset.filter (fun Q' ↦ P'.card = Q'.card) =
        Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card) := by
    intro P' hP'
    have hltP : P'.card < P.card :=
      Finset.card_lt_card (Finset.mem_ssubsets.mp (Finset.mem_filter.mp hP').1)
    ext Q'
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_ssubsets, Finset.ssubset_def]
    refine ⟨fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, fun h ↦ ?_⟩, hc⟩, fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, hc⟩⟩
    have := Finset.card_le_card h; omega
  have hsum_eq :
      (∑ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
        ∑ Q' ∈ Q.powerset.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ (P \ P').card : ℂ) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            v ((G ∪ (Q \ Q')) \ (P \ P')) * v ((G ∪ Q') \ P')) =
      - ∑ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
          ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    rw [hsubQ P' hP', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rw [pow_succ]; push_cast; ring
  rw [hsum_eq] at hzero
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hzero)

/-- Pinned-mode normalized recursion identity: when $v(G) \neq 0$, dividing
`wick_tilde_mul_eq_sum` by $v(G)^2$ decomposes $v((G \cup Q) \setminus P) / v(G)$. -/
theorem wick_tilde_div_eq_sum {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {p₀ : Fin l} (hv : InCorrelatedClass k n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hp₀ : p₀ ∈ P) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
        ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  have hmul := wick_tilde_mul_eq_sum hv hPG hlt hPQ hk hp₀
  have hvG2 : v G ^ 2 ≠ 0 := pow_ne_zero 2 hvG
  calc v ((G ∪ Q) \ P) / v G
      = (v G * v ((G ∪ Q) \ P)) / v G ^ 2 := by field_simp [hvG]
    _ = _ := by
      rw [hmul, Finset.sum_div]
      refine Finset.sum_congr rfl fun P' _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun Q' _ ↦ ?_
      field_simp [hvG, hvG2]

end PinnedModeLemmas

/-! ### 3. Recursive extended Wick's rule -/

section WickRecursionTheorem

/-- Polynomial (division-free) recursive extended Wick's rule restricted to $|P'| = |Q'|$: holds
even when $v(G) = 0$ and without requiring $|G| = n$. -/
theorem wick_recursion_mul_card_eq {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hPQ : P.card = Q.card) (hk : k < P.card) :
    (P.card : ℂ) * v G * v ((G ∪ Q) \ P) =
      ∑ P' ∈ P.ssubsets,
        ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * (P'.card : ℂ) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) := by
  have hsum :
      ∑ p₀ ∈ P, v G * v ((G ∪ Q) \ P) =
        ∑ p₀ ∈ P, ∑ P' ∈ P.ssubsets.filter (p₀ ∈ ·),
          ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) :=
    Finset.sum_congr rfl fun p₀ hp₀ ↦ wick_tilde_mul_eq_sum hv hPG hlt hPQ hk hp₀
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  rw [hsum]
  simp_rw [Finset.sum_filter (s := P.ssubsets)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P' hP' ↦ ?_
  have hsub : P' ⊆ P := (Finset.mem_ssubsets.mp hP').1
  have hfilt : P.filter (· ∈ P') = P' := by
    ext x; simp only [Finset.mem_filter]; exact ⟨And.right, fun hx ↦ ⟨hsub hx, hx⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Q' _ ↦ by ring

/-- Equivalence of the $|P'| = |Q'|$-restricted and unrestricted proper-subset sums for any
$n$-particle state $\ket{v}$ and reference set $G$ with $|G| = n$. -/
theorem wick_ssubsets_sum_card_eq {l n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : IsNParticleState n v) (hG : G.card = n) (hPG : P ⊆ G) (hGQ : Disjoint G Q)
    (c : Finset (Fin l) → Finset (Fin l) → ℂ) :
    (∑ P' ∈ P.ssubsets,
      ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
        c P' Q' * v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P'))) =
    ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
      c P' Q' * v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) := by
  refine Finset.sum_congr rfl fun P' hP' ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q' hQ' ↦ ?_
  by_cases hc : P'.card = Q'.card
  · simp [hc]
  · have hv0 : v ((G ∪ Q') \ P') = 0 :=
      apply_excitation_eq_zero_of_card_ne hv hG
        (Finset.Subset.trans (Finset.mem_ssubsets.mp hP').1 hPG)
        (Disjoint.mono_right (Finset.mem_ssubsets.mp hQ').1 hGQ) hc
    simp [hc, hv0]

/-- Polynomial (division-free) recursive extended Wick's rule over all proper subsets
$P' \subsetneq P$ and $Q' \subsetneq Q$ when $|G| = n$. -/
theorem wick_recursion_mul {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hG : G.card = n) (hPG : P ⊆ G)
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hPQ : P.card = Q.card) (hk : k < P.card) :
    (P.card : ℂ) * v G * v ((G ∪ Q) \ P) =
      ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
        ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * (P'.card : ℂ) *
          (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
          v ((G ∪ Q') \ P') * v ((G ∪ (Q \ Q')) \ (P \ P')) := by
  rw [wick_recursion_mul_card_eq hv hPG hlt hPQ hk]
  exact wick_ssubsets_sum_card_eq ((inCorrelatedClass_iff k n v).mp hv).1 hG hPG
    (disjoint_of_forall_lt hlt) _

/-- Normalized recursive extended Wick's rule restricted to $|P'| = |Q'|$ when $v(G) \neq 0$. -/
theorem wick_recursion_card_eq {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ P' ∈ P.ssubsets,
        ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  have hmul := wick_recursion_mul_card_eq hv hPG hlt hPQ hk
  have hPne : (P.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (P.card : ℂ) * v G ^ 2 ≠ 0 := mul_ne_zero hPne (pow_ne_zero 2 hvG)
  calc v ((G ∪ Q) \ P) / v G
      = ((P.card : ℂ) * v G * v ((G ∪ Q) \ P)) / ((P.card : ℂ) * v G ^ 2) := by
        field_simp [hPne, hvG]
    _ = _ := by
      rw [hmul, Finset.sum_div]
      refine Finset.sum_congr rfl fun P' _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun Q' _ ↦ ?_
      field_simp [hPne, hvG, hden]

/-- Recursive extended Wick's rule for a general ordered reference set $G < Q$: for any
$\ket{v} \in \mathcal{G}_k$, reference set $G$ with $|G| = n$ and $v(G) \neq 0$, $P \subseteq G$,
$Q$ strictly above $G$, and $|P| = |Q| > k$, the excitation amplitude ratio decomposes into
strictly smaller excitation amplitudes. -/
theorem wick_recursion {l k n : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hG : G.card = n) (hPG : P ⊆ G)
    (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hPQ : P.card = Q.card) (hk : k < P.card)
    (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
        ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
          (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
          (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  rw [wick_recursion_card_eq hv hPG hlt hPQ hk hvG]
  refine Finset.sum_congr rfl fun P' hP' ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q' hQ' ↦ ?_
  by_cases hc : P'.card = Q'.card
  · simp [hc]
  · have hv0 : v ((G ∪ Q') \ P') = 0 :=
      apply_excitation_eq_zero_of_card_ne ((inCorrelatedClass_iff k n v).mp hv).1 hG
        (Finset.Subset.trans (Finset.mem_ssubsets.mp hP').1 hPG)
        (Disjoint.mono_right (Finset.mem_ssubsets.mp hQ').1 (disjoint_of_forall_lt hlt)) hc
    simp [hc, hv0]

/-- Polynomial (division-free) specialization of the recursive extended Wick's rule to
$G = \mathrm{initialModes}\,l\,n$. -/
theorem wick_recursion_mul_initialModes {l k n : ℕ} {v : FockSpace l} {P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hn : n ≤ l) (hPG : P ⊆ initialModes l n)
    (hQG : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n)
    (hPQ : P.card = Q.card) (hk : k < P.card) :
    (P.card : ℂ) * v (initialModes l n) * v ((initialModes l n ∪ Q) \ P) =
      ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
        ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * (P'.card : ℂ) *
          (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
          v ((initialModes l n ∪ Q') \ P') *
          v ((initialModes l n ∪ (Q \ Q')) \ (P \ P')) :=
  wick_recursion_mul hv (card_initialModes hn) hPG (initialModes_lt_of_subset_compl hQG) hPQ hk

/-- Recursive extended Wick's rule specialized directly to the canonical initial reference state
$G = \mathrm{initialModes}\,l\,n$. -/
theorem wick_recursion_initialModes {l k n : ℕ} {v : FockSpace l} {P Q : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hn : n ≤ l) (hPG : P ⊆ initialModes l n)
    (hQG : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hvG : v (initialModes l n) ≠ 0) :
    v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
      ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
        ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
          (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
          (v ((initialModes l n ∪ Q') \ P') / v (initialModes l n)) *
          (v ((initialModes l n ∪ (Q \ Q')) \ (P \ P')) / v (initialModes l n)) :=
  wick_recursion hv (card_initialModes hn) hPG (initialModes_lt_of_subset_compl hQG) hPQ hk hvG

end WickRecursionTheorem

/-! ### 4. Slater determinant Wick rule for $\mathcal{G}_1$ -/

section SlaterWickDeterminant

/-- The $m \times m$ matrix of single-particle excitation amplitude ratios
$v((G \cup \{q_j\}) \setminus \{p_i\}) / v(G)$ ordered by `Finset.orderEmbOfFin`. -/
noncomputable def singleExcitationMatrix {l m : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l))
    (hP : P.card = m) (hQ : Q.card = m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ v ((G ∪ {Q.orderEmbOfFin hQ j}) \ {P.orderEmbOfFin hP i}) / v G

theorem singleExcitationMatrix_def {l m : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l))
    (hP : P.card = m) (hQ : Q.card = m) :
    singleExcitationMatrix v G P Q hP hQ =
      fun i j ↦ v ((G ∪ {Q.orderEmbOfFin hQ j}) \ {P.orderEmbOfFin hP i}) / v G := by rfl

@[simp] theorem singleExcitationMatrix_apply {l m : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l))
    (hP : P.card = m) (hQ : Q.card = m) (i j : Fin m) :
    singleExcitationMatrix v G P Q hP hQ i j =
      v ((G ∪ {Q.orderEmbOfFin hQ j}) \ {P.orderEmbOfFin hP i}) / v G := by rfl

private lemma inversions_orderEmbOfFin_sdiff {l m : ℕ} {Q : Finset (Fin l)}
    (hQ : Q.card = m + 1) (j : Fin (m + 1)) :
    inversions {Q.orderEmbOfFin hQ j} (Q \ {Q.orderEmbOfFin hQ j}) = (j : ℕ) := by
  let e := Q.orderEmbOfFin hQ
  rw [inversions_singleton_left]
  have hfilt : (Q \ {e j}).filter (· < e j) = Q.filter (· < e j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hx, _⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hx, ne_of_lt hlt⟩, hlt⟩⟩
  rw [hfilt, ← Fin.card_Iio j]
  symm
  refine Finset.card_bij (fun (i : Fin (m + 1)) _ ↦ e i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Q hQ i,
      e.strictMono (Finset.mem_Iio.mp hi)⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun q hq ↦ ?_)
  obtain ⟨hqQ, hqlt⟩ := Finset.mem_filter.mp hq
  have hmem : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin Q hQ]; exact hqQ
  rcases hmem with ⟨i, rfl⟩
  exact ⟨i, Finset.mem_Iio.mpr (e.lt_iff_lt.mp hqlt), rfl⟩

/-- Slater determinant Wick rule: for any Slater state $\ket{v} \in \mathcal{G}_1$ with
$v(G) \neq 0$, $P \subseteq G$, $G < Q$, and $|P| = |Q| = m$,
$$v((G \cup Q) \setminus P) / v(G) = (-1)^{m(m-1)/2}
  \det_{p \in P,\, q \in Q} \left[v((G \cup \{q\}) \setminus \{p\}) / v(G)\right].$$ -/
theorem slater_wick_det {l n m : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    (hv : InCorrelatedClass 1 n v) (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q)
    (hP : P.card = m) (hQ : Q.card = m) (hvG : v G ≠ 0) :
    v ((G ∪ Q) \ P) / v G =
      ((-1 : ℤ) ^ (m * (m - 1) / 2) : ℂ) * (singleExcitationMatrix v G P Q hP hQ).det := by
  induction m generalizing P Q with
  | zero =>
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    have hQe : Q = ∅ := Finset.card_eq_zero.mp hQ
    subst hPe hQe
    simp [hvG]
  | succ m ih =>
    have hGQ : Disjoint G Q := disjoint_of_forall_lt hlt
    let eP := P.orderEmbOfFin hP
    let eQ := Q.orderEmbOfFin hQ
    let p₀ := eP 0
    have hp₀P : p₀ ∈ P := Finset.orderEmbOfFin_mem P hP 0
    have hp₀G : p₀ ∈ G := hPG hp₀P
    let A := G \ {p₀}
    let B := ((G ∪ Q) \ P) ∪ {p₀}
    have hBA : B \ A = insert p₀ Q := by
      ext x
      simp only [A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      have h1 : x ∈ P → x ∈ G := (hPG ·)
      have h2 : x ∈ G → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hGQ hx
      have h3 : x = p₀ → x ∈ G := fun h ↦ h ▸ hp₀G
      tauto
    have hp₀Q : p₀ ∉ Q := Finset.disjoint_left.mp hGQ hp₀G
    have h0 : pluckerComponent 1 v A B = 0 :=
      ((inCorrelatedClass_iff_pluckerComponent 1 n v).mp hv).2 A B
    rw [pluckerComponent_def, hBA, Finset.powersetCard_one, Finset.sum_map,
      Finset.sum_insert hp₀Q] at h0
    dsimp only [Function.Embedding.coeFn_mk] at h0
    have hAp₀ : A ∪ {p₀} = G :=
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hp₀G)
    have hBp₀ : B \ {p₀} = (G ∪ Q) \ P :=
      Finset.union_sdiff_cancel_right
        (Finset.disjoint_singleton_right.mpr fun h ↦
          (Finset.mem_sdiff.mp h).2 hp₀P)
    have hcP' : (P \ {p₀}).card = m := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp₀P)
      rw [Finset.card_singleton, hP] at hc; omega
    have hsign_p₀ :
        (shuffleSign A {p₀} : ℂ) * (shuffleSign ((G ∪ Q) \ P) {p₀} : ℂ) = -1 := by
      have hAdecomp : A = (G \ P) ∪ (P \ {p₀}) := by
        ext x; simp only [A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        have h1 : x ∈ P → x ∈ G := (hPG ·)
        have h2 : x = p₀ → x ∈ P := fun h ↦ h ▸ hp₀P
        by_cases hxP : x ∈ P <;> tauto
      have hd1 : Disjoint (G \ P) (P \ {p₀}) :=
        Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
      have hd2 : Disjoint (G \ P) Q := Disjoint.mono_left Finset.sdiff_subset hGQ
      have hp₀_lt_P' : shuffleSign {p₀} (P \ {p₀}) = 1 := by
        refine shuffleSign_eq_one_of_lt fun a ha b hb ↦ ?_
        rw [Finset.mem_singleton.mp ha]
        obtain ⟨hbP, hbne⟩ := Finset.mem_sdiff.mp hb
        have hmem : b ∈ Set.range eP := by rw [Finset.range_orderEmbOfFin P hP]; exact hbP
        rcases hmem with ⟨i, rfl⟩
        have hi0 : i ≠ 0 := fun h ↦ hbne (Finset.mem_singleton.mpr (congrArg eP h))
        exact eP.strictMono (Fin.pos_of_ne_zero hi0)
      have hp₀_lt_Q : shuffleSign {p₀} Q = 1 :=
        shuffleSign_eq_one_of_lt fun a ha q hq ↦
          (Finset.mem_singleton.mp ha) ▸ hlt p₀ hp₀G q hq
      have hZ : shuffleSign A {p₀} * shuffleSign ((G ∪ Q) \ P) {p₀} = -1 := by
        rw [hAdecomp, excitation_eq_sdiff_union (Disjoint.mono_left hPG hGQ),
          shuffleSign_union_left hd1 {p₀}, shuffleSign_union_left hd2 {p₀},
          shuffleSign_comm (Finset.disjoint_singleton_right.mpr
            fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self p₀)),
          shuffleSign_comm (Finset.disjoint_singleton_right.mpr hp₀Q),
          hp₀_lt_P', hp₀_lt_Q, Finset.card_singleton, hcP', hQ, mul_one, mul_one, mul_one,
          mul_one, pow_succ]
        calc shuffleSign (G \ P) {p₀} * (-1 : ℤ) ^ m *
                (shuffleSign (G \ P) {p₀} * ((-1 : ℤ) ^ m * -1))
            = (shuffleSign (G \ P) {p₀} * shuffleSign (G \ P) {p₀}) *
                ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (-1) := by ring
          _ = -1 := by rw [shuffleSign_mul_self, neg_one_pow_mul_self_int, one_mul, one_mul]
      exact_mod_cast hZ
    rw [hAp₀, hBp₀] at h0
    have hterm0 : (shuffleSign A {p₀} : ℂ) * (shuffleSign ((G ∪ Q) \ P) {p₀} : ℂ) *
        v G * v ((G ∪ Q) \ P) = -(v G * v ((G ∪ Q) \ P)) := by
      rw [hsign_p₀]; ring
    rw [hterm0] at h0
    have hreindex :
        (∑ x ∈ Q, (shuffleSign A {x} : ℂ) * (shuffleSign (B \ {x}) {x} : ℂ) *
          v (A ∪ {x}) * v (B \ {x})) =
        ∑ j : Fin (m + 1),
          (((-1 : ℤ) ^ m * (-1 : ℤ) ^ (j : ℕ) : ℤ) : ℂ) *
            v ((G ∪ {eQ j}) \ {p₀}) * v ((G ∪ (Q \ {eQ j})) \ (P \ {p₀})) := by
      symm
      refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ eQ j)
        (fun j _ ↦ Finset.orderEmbOfFin_mem Q hQ j)
        (fun _ _ _ _ h ↦ eQ.injective h)
        (fun q hq ↦ ?_)
        (fun j _ ↦ ?_)
      · have hmem : q ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin Q hQ]; exact hq
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩
      · have hqjQ : eQ j ∈ Q := Finset.orderEmbOfFin_mem Q hQ j
        have hAq : A ∪ {eQ j} = (G ∪ {eQ j}) \ {p₀} := by
          ext x; simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          have : x = eQ j → x ≠ p₀ := fun h hp ↦ hp₀Q (hp ▸ h ▸ hqjQ); tauto
        have hBq : B \ {eQ j} = (G ∪ (Q \ {eQ j})) \ (P \ {p₀}) := by
          ext x
          simp only [B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          have h1 : x ∈ P → x ∈ G := (hPG ·)
          have h2 : x ∈ G → x ∉ Q := fun hx ↦ Finset.disjoint_left.mp hGQ hx
          have h3 : x = p₀ → x ∈ P := fun h ↦ h ▸ hp₀P
          have h4 : x = eQ j → x ∈ Q := fun h ↦ h ▸ hqjQ
          tauto
        have hsA : shuffleSign A {eQ j} = 1 :=
          shuffleSign_eq_one_of_lt fun g hg q hq ↦
            (Finset.mem_singleton.mp hq) ▸ hlt g (Finset.sdiff_subset hg) (eQ j) hqjQ
        have hsB : shuffleSign (B \ {eQ j}) {eQ j} = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j : ℕ) := by
          have hcQ' : (Q \ {eQ j}).card = m := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hqjQ)
            rw [Finset.card_singleton, hQ] at hc; omega
          have hdB : Disjoint (G \ (P \ {p₀})) (Q \ {eQ j}) :=
            Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hGQ
          have hsG : shuffleSign (G \ (P \ {p₀})) {eQ j} = 1 :=
            shuffleSign_eq_one_of_lt fun g hg q hq ↦
              (Finset.mem_singleton.mp hq) ▸ hlt g (Finset.sdiff_subset hg) (eQ j) hqjQ
          rw [hBq, excitation_eq_sdiff_union
            (Disjoint.mono (Finset.Subset.trans Finset.sdiff_subset hPG) Finset.sdiff_subset hGQ),
            shuffleSign_union_left hdB {eQ j}, hsG, one_mul,
            shuffleSign_comm (Finset.disjoint_singleton_right.mpr
              fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)),
            hcQ', Finset.card_singleton, mul_one, shuffleSign_def,
            inversions_orderEmbOfFin_sdiff hQ j]
        rw [hsA, hsB, hAq, hBq]; push_cast; ring
    rw [hreindex] at h0
    have hmul_eq : v G * v ((G ∪ Q) \ P) =
        ∑ j : Fin (m + 1),
          (((-1 : ℤ) ^ m * (-1 : ℤ) ^ (j : ℕ) : ℤ) : ℂ) *
            v ((G ∪ {eQ j}) \ {p₀}) * v ((G ∪ (Q \ {eQ j})) \ (P \ {p₀})) :=
      neg_add_eq_zero.mp h0
    have hvG2 : v G ^ 2 ≠ 0 := pow_ne_zero 2 hvG
    have hdiv_eq : v ((G ∪ Q) \ P) / v G =
        ∑ j : Fin (m + 1),
          (((-1 : ℤ) ^ m * (-1 : ℤ) ^ (j : ℕ) : ℤ) : ℂ) *
            (v ((G ∪ {eQ j}) \ {p₀}) / v G) *
            (v ((G ∪ (Q \ {eQ j})) \ (P \ {p₀})) / v G) := by
      calc v ((G ∪ Q) \ P) / v G = (v G * v ((G ∪ Q) \ P)) / v G ^ 2 := by field_simp [hvG]
        _ = _ := by
          rw [hmul_eq, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hvG, hvG2]
    rw [hdiv_eq, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqjQ : eQ j ∈ Q := Finset.orderEmbOfFin_mem Q hQ j
    have hcQ' : (Q \ {eQ j}).card = m := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hqjQ)
      rw [Finset.card_singleton, hQ] at hc; omega
    have hIH := ih (Finset.Subset.trans Finset.sdiff_subset hPG)
      (fun g hg q hq ↦ hlt g hg q (Finset.sdiff_subset hq)) hcP' hcQ'
    have heP_succ : (fun t : Fin m ↦ eP t.succ) = (P \ {p₀}).orderEmbOfFin hcP' := by
      refine Finset.orderEmbOfFin_unique hcP' (fun t ↦ ?_)
        (eP.strictMono.comp (Fin.strictMono_succ))
      exact Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem P hP t.succ,
        Finset.notMem_singleton.mpr fun h ↦ Fin.succ_ne_zero t (eP.injective h)⟩
    have heQ_succAbove : (fun t : Fin m ↦ eQ (j.succAbove t)) =
        (Q \ {eQ j}).orderEmbOfFin hcQ' := by
      refine Finset.orderEmbOfFin_unique hcQ' (fun t ↦ ?_)
        (eQ.strictMono.comp (Fin.strictMono_succAbove j))
      exact Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem Q hQ (j.succAbove t),
        Finset.notMem_singleton.mpr fun h ↦ Fin.succAbove_ne j t (eQ.injective h)⟩
    have hsubmat : (singleExcitationMatrix v G P Q hP hQ).submatrix Fin.succ j.succAbove =
        singleExcitationMatrix v G (P \ {p₀}) (Q \ {eQ j}) hcP' hcQ' := by
      ext r s
      simp only [Matrix.submatrix_apply, singleExcitationMatrix_apply]
      rw [← congrFun heP_succ r, ← congrFun heQ_succAbove s]
    have htri : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
      rcases m with _ | d
      · simp
      · simp only [Nat.add_sub_cancel]
        rw [show (d + 1 + 1) * (d + 1) = 2 * (d + 1) + (d + 1) * d by ring,
          Nat.mul_add_div (by decide)]
    rw [hIH, hsubmat, singleExcitationMatrix_apply, Nat.add_sub_cancel, htri, pow_add]
    push_cast; ring

/-- Slater determinant Wick rule specialized to $G = \mathrm{initialModes}\,l\,n$. -/
theorem slater_wick_det_initialModes {l n m : ℕ} {v : FockSpace l} {P Q : Finset (Fin l)}
    (hv : InCorrelatedClass 1 n v) (hPG : P ⊆ initialModes l n)
    (hQG : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n)
    (hP : P.card = m) (hQ : Q.card = m) (hvG : v (initialModes l n) ≠ 0) :
    v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
      ((-1 : ℤ) ^ (m * (m - 1) / 2) : ℂ) *
        (singleExcitationMatrix v (initialModes l n) P Q hP hQ).det :=
  slater_wick_det hv hPG (initialModes_lt_of_subset_compl hQG) hP hQ hvG

end SlaterWickDeterminant

/-! ### 5. Connected excitation amplitudes -/

section ConnectedAmplitudes

/-- Connected excitation amplitude $v^{(c)}_{P, Q}$ relative to reference occupation set $G$,
measuring the deviation of $v((G \cup Q) \setminus P) / v(G)$ from the recursive extended Wick's
rule. -/
noncomputable def connectedAmplitude {l : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l)) : ℂ :=
  v ((G ∪ Q) \ P) / v G -
    ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
      ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
        (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
        (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G)

theorem connectedAmplitude_def {l : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l)) :
    connectedAmplitude v G P Q =
      v ((G ∪ Q) \ P) / v G -
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by rfl

/-- For single-mode hole sets $|P| = 1$, $v^{(c)}_{P, Q} = v((G \cup Q) \setminus P) / v(G)$. -/
@[simp] theorem connectedAmplitude_card_one {l : ℕ} (v : FockSpace l) (G : Finset (Fin l))
    {P : Finset (Fin l)} (Q : Finset (Fin l)) (hP : P.card = 1) :
    connectedAmplitude v G P Q = v ((G ∪ Q) \ P) / v G := by
  rw [connectedAmplitude_def, sub_eq_self]
  refine Finset.sum_eq_zero fun P' hP' ↦ Finset.sum_eq_zero fun Q' _ ↦ ?_
  have hc0 : P'.card = 0 := by
    have hlt := Finset.card_lt_card (Finset.mem_ssubsets.mp hP')
    omega
  simp [hc0]

/-- At empty excitation $(P, Q) = (\varnothing, \varnothing)$, $v^{(c)}_{\varnothing, \varnothing}
= 1$ whenever $v(G) \neq 0$. -/
@[simp] theorem connectedAmplitude_empty {l : ℕ} {v : FockSpace l} (G : Finset (Fin l))
    (hvG : v G ≠ 0) :
    connectedAmplitude v G ∅ ∅ = 1 := by
  have he : (∅ : Finset (Fin l)).ssubsets = ∅ := by ext S; simp [Finset.mem_ssubsets]
  rw [connectedAmplitude_def, he]
  simp [hvG]

/-- On the $n$-particle sector with $|G| = n$, $P \subseteq G$, and $G \cap Q = \varnothing$,
`connectedAmplitude` restricts to $|P'| = |Q'|$ in its proper-subset sum. -/
theorem connectedAmplitude_eq_sub_sum_card_eq {l n : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) :
    connectedAmplitude v G P Q =
      v ((G ∪ Q) \ P) / v G -
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  rw [connectedAmplitude_def]
  congr 1
  refine Finset.sum_congr rfl fun P' hP' ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q' hQ' ↦ ?_
  by_cases hc : P'.card = Q'.card
  · simp [hc]
  · have hv0 : v ((G ∪ Q') \ P') = 0 :=
      apply_excitation_eq_zero_of_card_ne hv hG
        (Finset.Subset.trans (Finset.mem_ssubsets.mp hP').1 hPG)
        (Disjoint.mono_right (Finset.mem_ssubsets.mp hQ').1 hGQ) hc
    simp [hc, hv0]

/-- Rearranged form of `connectedAmplitude_eq_sub_sum_card_eq` expressing
$v((G \cup Q) \setminus P) / v(G)$ as $v^{(c)}_{P, Q}$ plus the $|P'| = |Q'|$ proper-subset
sum. -/
theorem div_eq_connectedAmplitude_add_sum_card_eq {l n : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hGQ : Disjoint G Q) :
    v ((G ∪ Q) \ P) / v G =
      connectedAmplitude v G P Q +
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets.filter (fun Q' ↦ P'.card = Q'.card),
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  rw [connectedAmplitude_eq_sub_sum_card_eq hv hG hPG hGQ, sub_add_cancel]

/-- Connected excitation amplitudes $v^{(c)}_{P, Q}$ vanish for $|P| = |Q| > k$ on any state
$\ket{v} \in \mathcal{G}_k$ when $G < Q$ and $v(G) \neq 0$. -/
theorem connectedAmplitude_eq_zero_of_inCorrelatedClass {l k n : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : InCorrelatedClass k n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hlt : ∀ g ∈ G, ∀ q ∈ Q, g < q) (hPQ : P.card = Q.card)
    (hk : k < P.card) (hvG : v G ≠ 0) :
    connectedAmplitude v G P Q = 0 := by
  rw [connectedAmplitude_def, wick_recursion hv hG hPG hlt hPQ hk hvG, sub_self]

/-- Specialization of `connectedAmplitude_eq_zero_of_inCorrelatedClass` to
$G = \mathrm{initialModes}\,l\,n$. -/
theorem connectedAmplitude_initialModes_eq_zero_of_inCorrelatedClass {l k n : ℕ}
    {v : FockSpace l} {P Q : Finset (Fin l)} (hv : InCorrelatedClass k n v) (hn : n ≤ l)
    (hPG : P ⊆ initialModes l n) (hQG : Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n)
    (hPQ : P.card = Q.card) (hk : k < P.card) (hvG : v (initialModes l n) ≠ 0) :
    connectedAmplitude v (initialModes l n) P Q = 0 :=
  connectedAmplitude_eq_zero_of_inCorrelatedClass hv (card_initialModes hn) hPG
    (initialModes_lt_of_subset_compl hQG) hPQ hk hvG

end ConnectedAmplitudes

/-! ### 6. Non-vacuity and order-condition sharpness witnesses -/

section SharpnessAndNonVacuity

private lemma shuffleSign_eval4 (A B : Finset (Fin 4)) :
    shuffleSign A B =
      (-1 : ℤ) ^ ((A ×ˢ B).filter (fun p : Fin 4 × Fin 4 ↦ p.2 < p.1)).card := by
  rw [shuffleSign_def, inversions_def]

private lemma fourKet_props {S₁ S₂ S₃ S₄ U₁ U₂ : Finset (Fin 4)} {s : ℂ}
    (v : FockSpace 4)
    (hv : v = (1 / 2 : ℂ) • (fockBasis S₁ + fockBasis S₂ + s • fockBasis S₃ +
      fockBasis S₄))
    (hs : s = 1 ∨ s = -1)
    (hc : S₁.card = 2 ∧ S₂.card = 2 ∧ S₃.card = 2 ∧ S₄.card = 2)
    (hd : S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₁ ≠ S₄ ∧ S₂ ≠ S₃ ∧ S₂ ≠ S₄ ∧ S₃ ≠ S₄ ∧
      U₁ ≠ S₁ ∧ U₁ ≠ S₂ ∧ U₁ ≠ S₃ ∧ U₁ ≠ S₄ ∧
      U₂ ≠ S₁ ∧ U₂ ≠ S₂ ∧ U₂ ≠ S₃ ∧ U₂ ≠ S₄) :
    IsNParticleState 2 v ∧ fockNormSq v = 1 ∧
      v S₁ = 1 / 2 ∧ v S₂ = 1 / 2 ∧ v S₃ = s / 2 ∧ v S₄ = 1 / 2 ∧
      v U₁ = 0 ∧ v U₂ = 0 := by
  rcases hd with ⟨h12, h13, h14, h23, h24, h34, hu11, hu12, hu13, hu14, hu21, hu22, hu23, hu24⟩
  have hv1 : v S₁ = 1 / 2 := by simp [hv, fockBasis_apply, h12, h13, h14]
  have hv2 : v S₂ = 1 / 2 := by simp [hv, fockBasis_apply, h12.symm, h23, h24]
  have hv3 : v S₃ = s / 2 := by
    simp [hv, fockBasis_apply, h13.symm, h23.symm, h34]; ring
  have hv4 : v S₄ = 1 / 2 := by simp [hv, fockBasis_apply, h14.symm, h24.symm, h34.symm]
  have hu1 : v U₁ = 0 := by simp [hv, fockBasis_apply, hu11, hu12, hu13, hu14]
  have hu2 : v U₂ = 0 := by simp [hv, fockBasis_apply, hu21, hu22, hu23, hu24]
  have hout : ∀ T : Finset (Fin 4), T ∉ ({S₁, S₂, S₃, S₄} : Finset _) → v T = 0 := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    rcases hT with ⟨ne1, ne2, ne3, ne4⟩
    simp [hv, fockBasis_apply, ne1, ne2, ne3, ne4]
  have hn : IsNParticleState 2 v := (isNParticleState_iff 2 v).mpr fun T hT ↦ by
    by_cases hm : T ∈ ({S₁, S₂, S₃, S₄} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> [exact hc.1; exact hc.2.1; exact hc.2.2.1;
        exact hc.2.2.2]
    · exact False.elim (hT (hout T hm))
  have hnorm : fockNormSq v = 1 := by
    let K : Finset (Finset (Fin 4)) := {S₁, S₂, S₃, S₄}
    rw [fockNormSq_def, ← Finset.sum_sdiff (Finset.subset_univ K)]
    have hrest : ∑ T ∈ Finset.univ \ K, Complex.normSq (v T) = 0 :=
      Finset.sum_eq_zero fun T hT ↦ by rw [hout T (Finset.mem_sdiff.mp hT).2, map_zero]
    have hm1 : S₁ ∉ ({S₂, S₃, S₄} : Finset _) := by simp [h12, h13, h14]
    have hm2 : S₂ ∉ ({S₃, S₄} : Finset _) := by simp [h23, h24]
    have hm3 : S₃ ∉ ({S₄} : Finset _) := by simp [h34]
    rw [hrest, zero_add]
    dsimp only [K]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_singleton, hv1, hv2, hv3, hv4]
    rcases hs with rfl | rfl <;> norm_num
  exact ⟨hn, hnorm, hv1, hv2, hv3, hv4, hu1, hu2⟩

/-- Unit-normalized non-basis Slater state on $(l, n) = (4, 2)$ inhabiting all hypotheses of
`wick_recursion_initialModes` with non-vanishing double-excitation amplitude. -/
noncomputable def slaterWitnessOrdered : FockSpace 4 :=
  (1 / 2 : ℂ) • (fockBasis {0, 1} + fockBasis {0, 3} - fockBasis {1, 2} + fockBasis {2, 3})

theorem slaterWitnessOrdered_def :
    slaterWitnessOrdered =
      (1 / 2 : ℂ) • (fockBasis {0, 1} + fockBasis {0, 3} - fockBasis {1, 2} +
        fockBasis {2, 3}) := by rfl

/-- Joint intended-domain non-vacuity of `wick_recursion_initialModes` and
`connectedAmplitude_initialModes_eq_zero_of_inCorrelatedClass` on `slaterWitnessOrdered`. -/
theorem slaterWitnessOrdered_nonvacuous :
    fockNormSq slaterWitnessOrdered = 1 ∧
      InCorrelatedClass 1 2 slaterWitnessOrdered ∧
      slaterWitnessOrdered (initialModes 4 2) = 1 / 2 ∧
      slaterWitnessOrdered ((initialModes 4 2 ∪ {2, 3}) \ {0, 1}) = 1 / 2 ∧
      connectedAmplitude slaterWitnessOrdered (initialModes 4 2) {0, 1} {2, 3} = 0 := by
  have hveq : slaterWitnessOrdered =
      (1 / 2 : ℂ) • (fockBasis {0, 1} + fockBasis {0, 3} + (-1 : ℂ) • fockBasis {1, 2} +
        fockBasis {2, 3}) := by
    rw [slaterWitnessOrdered_def, neg_one_smul, ← sub_eq_add_neg]
  obtain ⟨hn, hnorm, hv01, hv03, hv12, hv23, hv02, hv13⟩ :=
    fourKet_props (U₁ := {0, 2}) (U₂ := {1, 3}) slaterWitnessOrdered hveq (Or.inr rfl)
      (by decide) (by decide)
  have hG1 : InCorrelatedClass 1 2 slaterWitnessOrdered := by
    rw [inCorrelatedClass_one_four_two_iff hn, hv01, hv23, hv02, hv13, hv03, hv12]; norm_num
  have hinit : initialModes 4 2 = ({0, 1} : Finset (Fin 4)) := by ext i; revert i; decide
  have hexc : (initialModes 4 2 ∪ ({2, 3} : Finset (Fin 4))) \ {0, 1} = {2, 3} := by
    rw [hinit]; decide
  refine ⟨hnorm, hG1, hinit ▸ hv01, hexc.symm ▸ hv23, ?_⟩
  refine connectedAmplitude_initialModes_eq_zero_of_inCorrelatedClass hG1 (by decide)
    (by rw [hinit]) (by rw [hinit]; decide) (by decide) (by decide) ?_
  rw [hinit, hv01]; norm_num

/-- Unit-normalized Slater state
$(\psi^\dagger_0 + \psi^\dagger_1)(\psi^\dagger_2 + \psi^\dagger_3)\ket{\varnothing} / 2
\in \mathcal{G}_1$ on $(l, n) = (4, 2)$ used to show necessity of $G < Q$. -/
noncomputable def slaterWitnessInterleaved : FockSpace 4 :=
  (1 / 2 : ℂ) • (fockBasis {0, 2} + fockBasis {0, 3} + fockBasis {1, 2} + fockBasis {1, 3})

theorem slaterWitnessInterleaved_def :
    slaterWitnessInterleaved =
      (1 / 2 : ℂ) • (fockBasis {0, 2} + fockBasis {0, 3} + fockBasis {1, 2} +
        fockBasis {1, 3}) := by rfl

/-- Sharpness of the ordering condition $G < Q$ in `wick_recursion`: for the unit-normalized
Slater state `slaterWitnessInterleaved` $\in \mathcal{G}_1$ and interleaved sets
$G = P = \{0, 2\}$, $Q = \{1, 3\}$, all other hypotheses hold yet `connectedAmplitude = 2 ≠ 0`
and the recursive Wick identity fails ($1 \neq -1$). -/
theorem wick_recursion_fails_without_order :
    let v := slaterWitnessInterleaved
    let G : Finset (Fin 4) := {0, 2}
    let P : Finset (Fin 4) := {0, 2}
    let Q : Finset (Fin 4) := {1, 3}
    fockNormSq v = 1 ∧
      InCorrelatedClass 1 2 v ∧
      G.card = 2 ∧ P ⊆ G ∧ Disjoint G Q ∧ P.card = Q.card ∧ 1 < P.card ∧ v G ≠ 0 ∧
      connectedAmplitude v G P Q = 2 ∧
      v ((G ∪ Q) \ P) / v G ≠
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G) := by
  dsimp only
  have hveq : slaterWitnessInterleaved =
      (1 / 2 : ℂ) • (fockBasis {0, 2} + fockBasis {0, 3} + (1 : ℂ) • fockBasis {1, 2} +
        fockBasis {1, 3}) := by
    rw [slaterWitnessInterleaved_def, one_smul]
  obtain ⟨hn, hnorm, hv02, hv03, hv12, hv13, hv01, hv23⟩ :=
    fourKet_props (U₁ := {0, 1}) (U₂ := {2, 3}) slaterWitnessInterleaved hveq (Or.inl rfl)
      (by decide) (by decide)
  have hG1 : InCorrelatedClass 1 2 slaterWitnessInterleaved := by
    rw [inCorrelatedClass_one_four_two_iff hn, hv01, hv23, hv02, hv13, hv03, hv12]; norm_num
  have hvc : connectedAmplitude slaterWitnessInterleaved {0, 2} {0, 2} {1, 3} = 2 := by
    rw [connectedAmplitude_eq_sub_sum_card_eq hn (by decide) (Finset.Subset.refl _) (by decide)]
    have hPss : ({0, 2} : Finset (Fin 4)).ssubsets = {∅, {0}, {2}} := by decide
    have hmP0 : (∅ : Finset (Fin 4)) ∉ ({{0}, {2}} : Finset (Finset (Fin 4))) := by decide
    have hmP1 : ({0} : Finset (Fin 4)) ∉ ({{2}} : Finset (Finset (Fin 4))) := by decide
    have hQ0 : ({1, 3} : Finset (Fin 4)).ssubsets.filter
        (fun Q' ↦ (∅ : Finset (Fin 4)).card = Q'.card) = {∅} := by decide
    have hQ1 : ({1, 3} : Finset (Fin 4)).ssubsets.filter
        (fun Q' ↦ ({0} : Finset (Fin 4)).card = Q'.card) = {{1}, {3}} := by decide
    have hQ2 : ({1, 3} : Finset (Fin 4)).ssubsets.filter
        (fun Q' ↦ ({2} : Finset (Fin 4)).card = Q'.card) = {{1}, {3}} := by decide
    have hmQ : ({1} : Finset (Fin 4)) ∉ ({{3}} : Finset (Finset (Fin 4))) := by decide
    rw [hPss, Finset.sum_insert hmP0, Finset.sum_insert hmP1, Finset.sum_singleton,
      hQ0, hQ1, hQ2, Finset.sum_singleton, Finset.sum_insert hmQ, Finset.sum_singleton,
      Finset.sum_insert hmQ, Finset.sum_singleton]
    have hsets :
        (({0, 2} : Finset (Fin 4)) ∪ {1, 3}) \ {0, 2} = {1, 3} ∧
        (({0, 2} : Finset (Fin 4)) ∪ {1}) \ {0} = {1, 2} ∧
        (({0, 2} : Finset (Fin 4)) ∪ ({1, 3} \ {1})) \ ({0, 2} \ {0}) = {0, 3} ∧
        (({0, 2} : Finset (Fin 4)) ∪ {3}) \ {0} = {2, 3} ∧
        (({0, 2} : Finset (Fin 4)) ∪ {1}) \ {2} = {0, 1} ∧
        (({0, 2} : Finset (Fin 4)) ∪ {3}) \ {2} = {0, 3} ∧
        (({0, 2} : Finset (Fin 4)) ∪ ({1, 3} \ {3})) \ ({0, 2} \ {2}) = {1, 2} := by decide
    rcases hsets with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
    have hcards :
        (({0, 2} : Finset (Fin 4)) \ {0}).card = 1 ∧
        (({0, 2} : Finset (Fin 4)) \ {2}).card = 1 ∧
        ({0, 2} : Finset (Fin 4)).card = 2 ∧
        ({0} : Finset (Fin 4)).card = 1 ∧
        ({2} : Finset (Fin 4)).card = 1 := by decide
    rcases hcards with ⟨hc1, hc2, hc3, hc4, hc5⟩
    have hsigns :
        shuffleSign (({0, 2} : Finset (Fin 4)) \ {0}) {0} = -1 ∧
        shuffleSign ({1} : Finset (Fin 4)) (({1, 3} : Finset (Fin 4)) \ {1}) = 1 ∧
        shuffleSign (({0, 2} : Finset (Fin 4)) \ {2}) {2} = 1 ∧
        shuffleSign ({3} : Finset (Fin 4)) (({1, 3} : Finset (Fin 4)) \ {3}) = -1 := by
      simp only [shuffleSign_eval4]; decide
    rcases hsigns with ⟨hsg1, hsg2, hsg3, hsg4⟩
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_add]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hc1, hc2, hc3, hc4, hc5, hsg1, hsg2, hsg3, hsg4,
      hv02, hv03, hv12, hv13, hv01, hv23]
    norm_num
  refine ⟨hnorm, hG1, by decide, Finset.Subset.refl _, by decide, by decide, by decide,
    by rw [hv02]; norm_num, hvc, fun heq ↦ ?_⟩
  rw [← sub_eq_zero, ← connectedAmplitude_def, hvc] at heq
  norm_num at heq

end SharpnessAndNonVacuity

end Papers.arxiv_2309_07956
