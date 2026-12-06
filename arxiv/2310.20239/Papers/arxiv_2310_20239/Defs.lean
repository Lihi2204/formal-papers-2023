module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared-Link Coded Caching and Placement Delivery Arrays (`arXiv:2310.20239`)

Shared-link coded caching model, placement delivery arrays (PDAs), PDA-to-scheme realization,
Maddah-Ali--Niesen (MN) PDA construction, full-memory boundary counterexample, and concrete
four-user example for Cheng--Wan--Elia--Caire, *Coded Caching Schemes for Multiaccess Topologies
via Combinatorial Design* (`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.SharedLinkScheme`, `SharedLinkScheme.worstCaseLoad`,
  `SharedLinkScheme.Realizes`, `IsExactSharedLinkAchievable`, `IsSharedLinkAchievable`,
  `trivialZeroMemSharedLinkScheme`, `trivialFullMemSharedLinkScheme`.
- `Papers.arxiv_2310_20239.PDAEntry`, `IsPDA`, `IsPDA.Z_lt_F`, `usedLabels`, `compressPDA`,
  `isPDA_compressPDA`, `IsPDA.of_candidate`, `pdaSharedLinkScheme`,
  `IsExactSharedLinkAchievable.of_isPDA`.
- `Papers.arxiv_2310_20239.mnCandidatePDA`, `not_exists_isPDA_mn_at_mu_eq_one`,
  `exists_mn_isPDA`, `exists_mn_sharedLinkScheme`, `mn_sharedLink_achievable`, `example1PDA`,
  `isPDA_example1PDA`, `example1Scheme`, `example1Scheme_realizes`.

## Source correspondence

- Section II.A, Eq. (1) (`GMACC-10-10.tex`, lines 239--253): `SharedLinkScheme`,
  `SharedLinkScheme.worstCaseLoad`, `SharedLinkScheme.Realizes`, `IsExactSharedLinkAchievable`,
  `IsSharedLinkAchievable`.
- Definition 1 (lines 254--277), Algorithm 1 (lines 285--300), and Lemma 1 (lines 280--283):
  `PDAEntry`, `IsPDA`, `pdaSharedLinkScheme`, `pdaSharedLinkScheme_realizes`,
  `IsExactSharedLinkAchievable.of_isPDA`.
- Lemma 2 (lines 314--318) and Example 1 (lines 320--363): `mnCandidatePDA`,
  `not_exists_isPDA_mn_at_mu_eq_one`, `exists_mn_isPDA`, `exists_mn_sharedLinkScheme`,
  `mn_sharedLink_achievable`, `example1PDA`, `isPDA_example1PDA`, `example1Scheme`.

## Formalization Notes

- Lemma 2 (line 316) includes $\mu = K / K = 1$ in the index set of a
  $(K, \binom{K}{K\mu}, \binom{K-1}{K\mu-1}, \binom{K}{K\mu+1})$ PDA; at $\mu = 1$ one has
  $S = \binom{K}{K+1} = 0$, contradicting $S > 0$ (`not_exists_isPDA_mn_at_mu_eq_one`).
  The PDA exists for $1 \le t < K$ (`exists_mn_isPDA`), while shared-link achievability holds for
  all $1 \le t \le K$ via the full-memory endpoint at $t = K$ (`mn_sharedLink_achievable`).
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

private lemma natCast_finset_sup_le {β : Type*} (s : Finset β) (f : β → ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ b ∈ s, (f b : ℝ) ≤ C) : ((s.sup f : ℕ) : ℝ) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
      rw [Finset.sup_insert]; change ((max (f a) (s.sup f) : ℕ) : ℝ) ≤ C; rw [Nat.cast_max]
      exact max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma maxLoad_nonneg {usr : Type*} [Fintype usr] (N F : ℕ) (len : (usr → Fin N) → ℕ) :
    (0 : ℝ) ≤
      (by classical exact (((Finset.univ : Finset (usr → Fin N)).sup len : ℕ) : ℝ) / (F : ℝ)) := by
  classical positivity

lemma div_le_maxLoad {usr : Type*} [Fintype usr] (N F : ℕ) (len : (usr → Fin N) → ℕ)
    (d : usr → Fin N) : (len d : ℝ) / (F : ℝ) ≤
      (by classical exact (((Finset.univ : Finset (usr → Fin N)).sup len : ℕ) : ℝ) / (F : ℝ)) := by
  classical
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ d))) (Nat.cast_nonneg F)

lemma maxLoad_le_of_forall {usr : Type*} [Fintype usr] {N F : ℕ} (hN : 0 < N) (hF : 0 < F)
    (len : (usr → Fin N) → ℕ) {R : ℝ} (h : ∀ d : usr → Fin N, (len d : ℝ) / (F : ℝ) ≤ R) :
    (by classical exact (((Finset.univ : Finset (usr → Fin N)).sup len : ℕ) : ℝ) / (F : ℝ)) ≤
      R := by
  classical
  have hF' : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hR : 0 ≤ R := le_trans (by positivity) (h fun _ ↦ ⟨0, hN⟩)
  rw [div_le_iff₀ hF']
  exact natCast_finset_sup_le Finset.univ len (mul_nonneg hR hF'.le)
    fun d _ ↦ (div_le_iff₀ hF').mp (h d)

lemma maxLoad_eq_of_forall {usr : Type*} [Fintype usr] {N : ℕ} (hN : 0 < N) (F : ℕ)
    (len : (usr → Fin N) → ℕ) {B : ℕ} (h : ∀ d : usr → Fin N, len d = B) :
    (by classical exact (((Finset.univ : Finset (usr → Fin N)).sup len : ℕ) : ℝ) / (F : ℝ)) =
      (B : ℝ) / (F : ℝ) := by
  classical
  have hne : (Finset.univ : Finset (usr → Fin N)).Nonempty := ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩
  rw [show Finset.univ.sup len = Finset.univ.sup (fun _ ↦ B) from
    Finset.sup_congr rfl fun d _ ↦ h d, Finset.sup_const hne]

/-! ### 1. Shared-link coded caching model -/

/-- An `F`-division `(K, M, N)` shared-link coded caching scheme over packet alphabet `A`. -/
structure SharedLinkScheme (K N F : ℕ) (usr : Type*) [Fintype usr] (A : Type*) where
  /-- Exact number of users equals `K`. -/ card_users : Fintype.card usr = K
  /-- Positive number of users. -/ pos_K : 0 < K
  /-- Positive library size. -/ pos_N : 0 < N
  /-- Positive subpacketization level. -/ pos_F : 0 < F
  /-- Number of packets cached by each user. -/ cacheSize : usr → ℕ
  /-- Cache placement encoder. -/ place : ∀ u : usr, (Fin N → Fin F → A) → (Fin (cacheSize u) → A)
  /-- Number of coded packets broadcast for each demand vector. -/
  broadcastLen : (usr → Fin N) → ℕ
  /-- Shared-link broadcast delivery encoder. -/
  deliver : ∀ d : usr → Fin N, (Fin N → Fin F → A) → (Fin (broadcastLen d) → A)
  /-- User decoding map recovering the requested file. -/
  decode : ∀ (u : usr) (d : usr → Fin N),
    (Fin (cacheSize u) → A) → (Fin (broadcastLen d) → A) → (Fin F → A)
  /-- Zero-error recovery guarantee for every library, demand vector, and user. -/
  decode_correct : ∀ (W : Fin N → Fin F → A) (d : usr → Fin N) (u : usr),
    decode u d (place u W) (deliver d W) = W (d u)

attribute [nolint defsWithUnderscore] SharedLinkScheme.cacheSize SharedLinkScheme.place
  SharedLinkScheme.broadcastLen SharedLinkScheme.deliver SharedLinkScheme.decode

namespace SharedLinkScheme
variable {K N F : ℕ} {usr : Type*} [Fintype usr] {A : Type*}

/-- Worst-case normalized shared-link transmission load `max_d (S_d / F)`. -/
@[nolint defsWithUnderscore]
noncomputable def worstCaseLoad (S : SharedLinkScheme K N F usr A) : ℝ :=
  by classical exact (((Finset.univ : Finset (usr → Fin N)).sup S.broadcastLen : ℕ) : ℝ) / (F : ℝ)

lemma worstCaseLoad_def (S : SharedLinkScheme K N F usr A) :
    S.worstCaseLoad = (by classical
      exact (((Finset.univ : Finset (usr → Fin N)).sup S.broadcastLen : ℕ) : ℝ) / (F : ℝ)) :=
  by rfl
lemma worstCaseLoad_nonneg (S : SharedLinkScheme K N F usr A) : 0 ≤ S.worstCaseLoad :=
  maxLoad_nonneg N F S.broadcastLen
lemma broadcastLen_div_le_worstCaseLoad (S : SharedLinkScheme K N F usr A) (d : usr → Fin N) :
    (S.broadcastLen d : ℝ) / (F : ℝ) ≤ S.worstCaseLoad := div_le_maxLoad N F S.broadcastLen d
lemma worstCaseLoad_le_of_forall_le (S : SharedLinkScheme K N F usr A) {R : ℝ}
    (h : ∀ d : usr → Fin N, (S.broadcastLen d : ℝ) / (F : ℝ) ≤ R) : S.worstCaseLoad ≤ R :=
  maxLoad_le_of_forall S.pos_N S.pos_F S.broadcastLen h
lemma worstCaseLoad_eq_of_forall_eq (S : SharedLinkScheme K N F usr A) {B : ℕ}
    (h : ∀ d : usr → Fin N, S.broadcastLen d = B) : S.worstCaseLoad = (B : ℝ) / (F : ℝ) :=
  maxLoad_eq_of_forall S.pos_N F S.broadcastLen h

/-- Memory-load realization predicate `(M, R)` for a shared-link scheme. -/
@[nolint defsWithUnderscore]
def Realizes (S : SharedLinkScheme K N F usr A) (M R : ℝ) : Prop :=
  0 ≤ M ∧ (∀ u : usr, (S.cacheSize u : ℝ) ≤ M * (F : ℝ)) ∧ S.worstCaseLoad ≤ R

lemma realizes_def (S : SharedLinkScheme K N F usr A) (M R : ℝ) : S.Realizes M R ↔
    0 ≤ M ∧ (∀ u : usr, (S.cacheSize u : ℝ) ≤ M * (F : ℝ)) ∧ S.worstCaseLoad ≤ R := by rfl
@[simp, grind =] lemma realizes_iff (S : SharedLinkScheme K N F usr A) (M R : ℝ) :
    S.Realizes M R ↔ 0 ≤ M ∧ (∀ u : usr, (S.cacheSize u : ℝ) ≤ M * (F : ℝ)) ∧
      S.worstCaseLoad ≤ R := by rfl

lemma Realizes.mono {S : SharedLinkScheme K N F usr A} {M M' R R' : ℝ}
    (h : S.Realizes M R) (hM : M ≤ M') (hR : R ≤ R') : S.Realizes M' R' := by
  rw [realizes_iff] at h ⊢
  exact ⟨le_trans h.1 hM,
    fun u ↦ le_trans (h.2.1 u) (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg F)),
    le_trans h.2.2 hR⟩

/-- Reindexing the user set of a shared-link scheme along an equivalence. -/
@[nolint defsWithUnderscore]
def reindex {usr' : Type*} [Fintype usr'] (e : usr ≃ usr')
    (S : SharedLinkScheme K N F usr A) : SharedLinkScheme K N F usr' A where
  card_users := (Fintype.card_congr e.symm).trans S.card_users
  pos_K := S.pos_K; pos_N := S.pos_N; pos_F := S.pos_F
  cacheSize u' := S.cacheSize (e.symm u'); place u' := S.place (e.symm u')
  broadcastLen d' := S.broadcastLen (d' ∘ e); deliver d' := S.deliver (d' ∘ e)
  decode u' d' := S.decode (e.symm u') (d' ∘ e)
  decode_correct W d' u' := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      S.decode_correct W (d' ∘ e) (e.symm u')

lemma worstCaseLoad_reindex {usr' : Type*} [Fintype usr'] (e : usr ≃ usr')
    (S : SharedLinkScheme K N F usr A) : (S.reindex e).worstCaseLoad = S.worstCaseLoad := by
  refine le_antisymm
    (worstCaseLoad_le_of_forall_le _ fun d' ↦ S.broadcastLen_div_le_worstCaseLoad (d' ∘ e))
    (S.worstCaseLoad_le_of_forall_le fun d ↦ ?_)
  simpa only [reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    (S.reindex e).broadcastLen_div_le_worstCaseLoad (d ∘ e.symm)

lemma Realizes.reindex {usr' : Type*} [Fintype usr'] (e : usr ≃ usr')
    {S : SharedLinkScheme K N F usr A} {M R : ℝ} (h : S.Realizes M R) :
    (S.reindex e).Realizes M R := by
  rw [realizes_iff] at h ⊢
  exact ⟨h.1, fun u' ↦ h.2.1 (e.symm u'), by simpa [worstCaseLoad_reindex] using h.2.2⟩

/-- Transporting a shared-link scheme along an equivalence of packet alphabets. -/
@[nolint defsWithUnderscore]
def mapAlphabet {A' : Type*} (eA : A ≃ A') (S : SharedLinkScheme K N F usr A) :
    SharedLinkScheme K N F usr A' where
  card_users := S.card_users; pos_K := S.pos_K; pos_N := S.pos_N; pos_F := S.pos_F
  cacheSize := S.cacheSize; place u W i := eA (S.place u (fun n l ↦ eA.symm (W n l)) i)
  broadcastLen := S.broadcastLen; deliver d W i := eA (S.deliver d (fun n l ↦ eA.symm (W n l)) i)
  decode u d z b l := eA (S.decode u d (fun i ↦ eA.symm (z i)) (fun i ↦ eA.symm (b i)) l)
  decode_correct W d u := by
    ext l; simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg eA (congrFun (S.decode_correct (fun n j ↦ eA.symm (W n j)) d u) l)

lemma Realizes.mapAlphabet {A' : Type*} (eA : A ≃ A') {S : SharedLinkScheme K N F usr A}
    {M R : ℝ} (h : S.Realizes M R) : (S.mapAlphabet eA).Realizes M R := by
  rw [realizes_iff] at h ⊢; exact ⟨h.1, h.2.1, h.2.2⟩

end SharedLinkScheme

/-- Exact achievability of `(M, R)` in the `(K, N)` shared-link coded caching model. -/
@[nolint defsWithUnderscore]
def IsExactSharedLinkAchievable (K N : ℕ) (M R : ℝ) : Prop :=
  ∃ (F : ℕ) (A : Type) (_ : Fintype A) (_ : Nontrivial A)
    (S : SharedLinkScheme K N F (Fin K) A), S.Realizes M R

@[simp, grind =] theorem isExactSharedLinkAchievable_iff (K N : ℕ) (M R : ℝ) :
    IsExactSharedLinkAchievable K N M R ↔ ∃ (F : ℕ) (A : Type) (_ : Fintype A) (_ : Nontrivial A)
      (S : SharedLinkScheme K N F (Fin K) A), S.Realizes M R := by rfl

/-- Epsilon-achievability of `(M, R)` in the `(K, N)` shared-link coded caching model. -/
@[nolint defsWithUnderscore]
def IsSharedLinkAchievable (K N : ℕ) (M R : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → IsExactSharedLinkAchievable K N M (R + ε)

@[simp, grind =] theorem isSharedLinkAchievable_iff (K N : ℕ) (M R : ℝ) :
    IsSharedLinkAchievable K N M R ↔
      0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → IsExactSharedLinkAchievable K N M (R + ε) := by rfl

theorem IsExactSharedLinkAchievable.isSharedLinkAchievable {K N : ℕ} {M R : ℝ}
    (h : IsExactSharedLinkAchievable K N M R) : IsSharedLinkAchievable K N M R := by
  rcases h with ⟨F, A, hA, hnt, S, hS⟩
  exact ⟨(SharedLinkScheme.realizes_iff _ _ _).mp hS |>.1,
    fun ε hε ↦ ⟨F, A, hA, hnt, S, hS.mono le_rfl (by linarith)⟩⟩

theorem IsExactSharedLinkAchievable.mono {K N : ℕ} {M M' R R' : ℝ}
    (h : IsExactSharedLinkAchievable K N M R) (hM : M ≤ M') (hR : R ≤ R') :
    IsExactSharedLinkAchievable K N M' R' := by
  rcases h with ⟨F, A, hA, hnt, S, hS⟩; exact ⟨F, A, hA, hnt, S, hS.mono hM hR⟩

theorem IsSharedLinkAchievable.mono {K N : ℕ} {M M' R R' : ℝ}
    (h : IsSharedLinkAchievable K N M R) (hM : M ≤ M') (hR : R ≤ R') :
    IsSharedLinkAchievable K N M' R' := by
  rw [isSharedLinkAchievable_iff] at h ⊢
  exact ⟨le_trans h.1 hM, fun ε hε ↦ (h.2 ε hε).mono hM (by linarith)⟩

theorem IsExactSharedLinkAchievable.of_scheme {K N F : ℕ} {usr : Type*} [Fintype usr]
    {A : Type*} [Finite A] [Nontrivial A] (S : SharedLinkScheme K N F usr A) {M R : ℝ}
    (hS : S.Realizes M R) : IsExactSharedLinkAchievable K N M R := by
  obtain ⟨n, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  let eU : usr ≃ Fin K := Fintype.equivFinOfCardEq S.card_users
  exact ⟨F, Fin n, inferInstance, eA.injective.nontrivial,
    (S.reindex eU).mapAlphabet eA, (hS.reindex eU).mapAlphabet eA⟩

/-- Trivial `1`-division zero-memory shared-link scheme broadcasting `min K N` uncoded packets. -/
@[nolint defsWithUnderscore]
def trivialZeroMemSharedLinkScheme (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (A : Type*) :
    SharedLinkScheme K N 1 (Fin K) A where
  card_users := Fintype.card_fin K; pos_K := hK; pos_N := hN; pos_F := zero_lt_one
  cacheSize _ := 0; place _ _ := Fin.elim0; broadcastLen _ := min K N
  deliver d W i := if hKN : K ≤ N then W (d (Fin.cast (min_eq_left hKN) i)) 0
    else W (Fin.cast (min_eq_right (Nat.le_of_not_ge hKN)) i) 0
  decode u d _ b _ := if hKN : K ≤ N then b (Fin.cast (min_eq_left hKN).symm u)
    else b (Fin.cast (min_eq_right (Nat.le_of_not_ge hKN)).symm (d u))
  decode_correct W d u := by
    ext l; rw [Fin.fin_one_eq_zero l]; by_cases hKN : K ≤ N <;> simp [hKN]

theorem trivialZeroMemSharedLinkScheme_realizes (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (A : Type*) :
    (trivialZeroMemSharedLinkScheme K N hK hN A).Realizes 0 ((min K N : ℕ) : ℝ) := by
  refine ⟨le_rfl, fun _ ↦ by
    simp only [trivialZeroMemSharedLinkScheme, Nat.cast_zero, zero_mul, le_refl], ?_⟩
  rw [SharedLinkScheme.worstCaseLoad_eq_of_forall_eq _ (B := min K N) fun _ ↦ rfl]; simp

theorem isExactSharedLinkAchievable_zero_min {K N : ℕ} (hK : 0 < K) (hN : 0 < N) :
    IsExactSharedLinkAchievable K N 0 ((min K N : ℕ) : ℝ) :=
  IsExactSharedLinkAchievable.of_scheme (trivialZeroMemSharedLinkScheme K N hK hN (ZMod 2))
    (trivialZeroMemSharedLinkScheme_realizes K N hK hN (ZMod 2))

theorem isExactSharedLinkAchievable_zero_K {K N : ℕ} (hK : 0 < K) (hN : 0 < N) :
    IsExactSharedLinkAchievable K N 0 (K : ℝ) :=
  (isExactSharedLinkAchievable_zero_min hK hN).mono le_rfl (Nat.cast_le.mpr (Nat.min_le_left K N))

/-- Trivial `1`-division full-memory shared-link scheme with zero transmission load. -/
@[nolint defsWithUnderscore]
def trivialFullMemSharedLinkScheme (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (A : Type*) :
    SharedLinkScheme K N 1 (Fin K) A where
  card_users := Fintype.card_fin K; pos_K := hK; pos_N := hN; pos_F := zero_lt_one
  cacheSize _ := N; place _ W n := W n 0; broadcastLen _ := 0; deliver _ _ := Fin.elim0
  decode u d z _ _ := z (d u)
  decode_correct W d u := by ext l; rw [Fin.fin_one_eq_zero l]

theorem trivialFullMemSharedLinkScheme_realizes (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (A : Type*) :
    (trivialFullMemSharedLinkScheme K N hK hN A).Realizes (N : ℝ) 0 := by
  refine ⟨Nat.cast_nonneg N, fun _ ↦ by simp [trivialFullMemSharedLinkScheme], ?_⟩
  rw [SharedLinkScheme.worstCaseLoad_eq_of_forall_eq _ fun _ ↦ rfl]; simp

theorem isExactSharedLinkAchievable_full {K N : ℕ} (hK : 0 < K) (hN : 0 < N) :
    IsExactSharedLinkAchievable K N (N : ℝ) 0 :=
  IsExactSharedLinkAchievable.of_scheme (trivialFullMemSharedLinkScheme K N hK hN (ZMod 2))
    (trivialFullMemSharedLinkScheme_realizes K N hK hN (ZMod 2))

/-! ### 2. Placement delivery arrays (PDAs) -/

/-- Entry of a Placement Delivery Array: cache marker `*` (`star`) or message label `msg s`. -/
inductive PDAEntry (α : Type*) | star | msg (s : α) deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqPDAEntry instDecidableEqPDAEntry.decEq
  instReprPDAEntry instReprPDAEntry.repr

namespace PDAEntry
/-- Maps a function over the message labels of a `PDAEntry`. -/
@[nolint defsWithUnderscore]
def map {α β : Type*} (f : α → β) : PDAEntry α → PDAEntry β
  | .star => .star | .msg s => .msg (f s)
@[simp] theorem map_star {α β : Type*} (f : α → β) :
    PDAEntry.map f (.star : PDAEntry α) = .star := by rfl
@[simp] theorem map_msg {α β : Type*} (f : α → β) (s : α) :
    PDAEntry.map f (.msg s) = .msg (f s) := by rfl
@[simp] theorem map_id {α : Type*} (e : PDAEntry α) : PDAEntry.map id e = e := by cases e <;> rfl
theorem map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (e : PDAEntry α) :
    PDAEntry.map (g ∘ f) e = PDAEntry.map g (PDAEntry.map f e) := by cases e <;> rfl
@[simp] theorem map_eq_star_iff {α β : Type*} {f : α → β} {e : PDAEntry α} :
    PDAEntry.map f e = .star ↔ e = .star := by cases e <;> simp
@[simp] theorem map_eq_msg_iff {α β : Type*} {f : α → β} {e : PDAEntry α} {b : β} :
    PDAEntry.map f e = .msg b ↔ ∃ a : α, e = .msg a ∧ f a = b := by cases e <;> simp
end PDAEntry

lemma c3_decode_eq {row col : Type*} [Fintype row] [Fintype col] {F S N : ℕ}
    (P : Matrix row col (PDAEntry (Fin S)))
    (hC3 : ∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : Fin S),
      (j₁, k₁) ≠ (j₂, k₂) → P j₁ k₁ = .msg s → P j₂ k₂ = .msg s →
      j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P j₁ k₂ = .star ∧ P j₂ k₁ = .star)
    {A : Type*} [AddCommGroup A] (eRow : row ≃ Fin F) (W : Fin N → Fin F → A)
    (d : col → Fin N) (k : col) (lookup : Fin N → ∀ j : row, P j k = .star → A)
    (hlookup : ∀ n j h, lookup n j h = W n (eRow j)) (l : Fin F) :
    let j := eRow.symm l
    (match h : P j k with
    | .star => lookup (d k) j h
    | .msg s =>
        let rem : Finset (row × col) := by
          classical
          exact (Finset.univ.filter (fun jk : row × col ↦ P jk.1 jk.2 = .msg s)).erase (j, k)
        (∑ jk ∈ Finset.univ.filter (fun jk : row × col ↦ P jk.1 jk.2 = .msg s),
          W (d jk.2) (eRow jk.1)) -
        ∑ jk ∈ rem,
          if h' : P jk.1 k = .star then lookup (d jk.2) jk.1 h' else 0) = W (d k) l := by
  classical
  intro j; split
  · next h => simp [hlookup, j]
  · next s h =>
      let filt := Finset.univ.filter (fun jk : row × col ↦ P jk.1 jk.2 = .msg s)
      have hmem : (j, k) ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hsum : ∑ jk ∈ filt.erase (j, k),
          (if h' : P jk.1 k = .star then lookup (d jk.2) jk.1 h' else 0) =
          ∑ jk ∈ filt.erase (j, k), W (d jk.2) (eRow jk.1) := by
        refine Finset.sum_congr rfl fun jk hjk ↦ ?_
        obtain ⟨hne, hjk'⟩ := Finset.mem_erase.mp hjk
        simp [(hC3 _ _ _ _ _ hne (Finset.mem_filter.mp hjk').2 h).2.2.1, hlookup]
      have htot := Finset.add_sum_erase filt (fun jk : row × col ↦ W (d jk.2) (eRow jk.1)) hmem
      change (∑ jk ∈ filt, W (d jk.2) (eRow jk.1)) -
        (∑ jk ∈ filt.erase (j, k), if h' : P jk.1 k = .star then lookup (d jk.2) jk.1 h' else 0) =
        W (d k) l
      rw [hsum, ← htot, add_sub_cancel_right]; simp [j]

/-- Predicate that an `F × K` array `P` over `PDAEntry (Fin S)` is a `(K, F, Z, S)` Placement
Delivery Array. -/
@[nolint defsWithUnderscore]
def IsPDA {row col : Type*} [Fintype row] [Fintype col]
    (K F Z S : ℕ) (P : Matrix row col (PDAEntry (Fin S))) : Prop :=
  0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card col = K ∧ Fintype.card row = F ∧
  (∀ k : col, #(Finset.univ.filter fun j : row ↦ P j k = .star) = Z) ∧
  (∀ s : Fin S, ∃ j : row, ∃ k : col, P j k = .msg s) ∧
  (∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : Fin S),
    (j₁, k₁) ≠ (j₂, k₂) → P j₁ k₁ = .msg s → P j₂ k₂ = .msg s →
    j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P j₁ k₂ = .star ∧ P j₂ k₁ = .star)

theorem isPDA_def {row col : Type*} [Fintype row] [Fintype col] {K F Z S : ℕ}
    {P : Matrix row col (PDAEntry (Fin S))} : IsPDA K F Z S P =
      (0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card col = K ∧ Fintype.card row = F ∧
      (∀ k : col, #(Finset.univ.filter fun j : row ↦ P j k = .star) = Z) ∧
      (∀ s : Fin S, ∃ j : row, ∃ k : col, P j k = .msg s) ∧
      (∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : Fin S), (j₁, k₁) ≠ (j₂, k₂) → P j₁ k₁ = .msg s →
        P j₂ k₂ = .msg s → j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P j₁ k₂ = .star ∧ P j₂ k₁ = .star)) := by rfl

@[simp] theorem isPDA_iff {row col : Type*} [Fintype row] [Fintype col] {K F Z S : ℕ}
    {P : Matrix row col (PDAEntry (Fin S))} : IsPDA K F Z S P ↔
      0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card col = K ∧ Fintype.card row = F ∧
      (∀ k : col, #(Finset.univ.filter fun j : row ↦ P j k = .star) = Z) ∧
      (∀ s : Fin S, ∃ j : row, ∃ k : col, P j k = .msg s) ∧
      (∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : Fin S), (j₁, k₁) ≠ (j₂, k₂) → P j₁ k₁ = .msg s →
        P j₂ k₂ = .msg s → j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P j₁ k₂ = .star ∧ P j₂ k₁ = .star) := by rfl

namespace IsPDA
variable {row col : Type*} [Fintype row] [Fintype col] {K F Z S : ℕ}
  {P : Matrix row col (PDAEntry (Fin S))}
lemma pos_K (h : IsPDA K F Z S P) : 0 < K := by exact h.1
lemma pos_F (h : IsPDA K F Z S P) : 0 < F := by exact h.2.1
lemma pos_Z (h : IsPDA K F Z S P) : 0 < Z := by exact h.2.2.1
lemma pos_S (h : IsPDA K F Z S P) : 0 < S := by exact h.2.2.2.1
lemma card_col (h : IsPDA K F Z S P) : Fintype.card col = K := by exact h.2.2.2.2.1
lemma card_row (h : IsPDA K F Z S P) : Fintype.card row = F := by exact h.2.2.2.2.2.1
lemma card_star_col (h : IsPDA K F Z S P) (k : col) :
    #(Finset.univ.filter fun j : row ↦ P j k = .star) = Z := by exact h.2.2.2.2.2.2.1 k
lemma exists_msg (h : IsPDA K F Z S P) (s : Fin S) :
    ∃ j : row, ∃ k : col, P j k = .msg s := by exact h.2.2.2.2.2.2.2.1 s
lemma c3 (h : IsPDA K F Z S P) {j₁ j₂ : row} {k₁ k₂ : col} {s : Fin S}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) (h1 : P j₁ k₁ = .msg s) (h2 : P j₂ k₂ = .msg s) :
    j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P j₁ k₂ = .star ∧ P j₂ k₁ = .star := by
  exact h.2.2.2.2.2.2.2.2 _ _ _ _ _ hne h1 h2

/-- In every `(K, F, Z, S)` PDA, `Z < F` because at least one message entry occurs. -/
theorem Z_lt_F (h : IsPDA K F Z S P) : Z < F := by
  obtain ⟨j, k, hjk⟩ := h.exists_msg ⟨0, h.pos_S⟩
  have hsub : (Finset.univ.filter fun i : row ↦ P i k = .star) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hm : j ∈ Finset.univ.filter fun i : row ↦ P i k = .star := by
        rw [heq]; exact Finset.mem_univ j
      simp only [Finset.mem_filter, hjk, reduceCtorEq, and_false] at hm⟩
  simpa [h.card_star_col k, h.card_row] using Finset.card_lt_card hsub

theorem reindex {row' col' : Type*} [Fintype row'] [Fintype col']
    (eRow : row ≃ row') (eCol : col ≃ col') (h : IsPDA K F Z S P) :
    IsPDA K F Z S (Matrix.reindex eRow eCol P) := by
  refine ⟨h.pos_K, h.pos_F, h.pos_Z, h.pos_S,
    (Fintype.card_congr eCol.symm).trans h.card_col,
    (Fintype.card_congr eRow.symm).trans h.card_row, fun k' ↦ ?_, fun s ↦ ?_, ?_⟩
  · have hbij : #(Finset.univ.filter fun j' : row' ↦ Matrix.reindex eRow eCol P j' k' = .star) =
        #(Finset.univ.filter fun j : row ↦ P j (eCol.symm k') = .star) :=
      Finset.card_bij (fun j' _ ↦ eRow.symm j')
        (fun j' hj' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩)
        (fun a b _ _ hab ↦ eRow.symm.injective hab)
        (fun j hj ↦ ⟨eRow j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    exact hbij.trans (h.card_star_col (eCol.symm k'))
  · obtain ⟨j, k, hjk⟩ := h.exists_msg s; exact ⟨eRow j, eCol k, by simp [hjk]⟩
  · intro j₁' j₂' k₁' k₂' s hne h1 h2
    have hne' : (eRow.symm j₁', eCol.symm k₁') ≠ (eRow.symm j₂', eCol.symm k₂') := fun heq ↦
      hne (Prod.ext (eRow.symm.injective (congrArg Prod.fst heq))
        (eCol.symm.injective (congrArg Prod.snd heq)))
    obtain ⟨hj, hk, hs1, hs2⟩ := h.c3 hne' h1 h2
    exact ⟨fun eqj ↦ hj (congrArg eRow.symm eqj), fun eqk ↦ hk (congrArg eCol.symm eqk), hs1, hs2⟩
end IsPDA

theorem isPDA_reindex_iff {row col row' col' : Type*} [Fintype row] [Fintype col]
    [Fintype row'] [Fintype col'] (eRow : row ≃ row') (eCol : col ≃ col')
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} :
    IsPDA K F Z S (Matrix.reindex eRow eCol P) ↔ IsPDA K F Z S P :=
  ⟨fun h ↦ (show Matrix.reindex eRow.symm eCol.symm (Matrix.reindex eRow eCol P) = P by
    ext j k; simp) ▸ h.reindex eRow.symm eCol.symm, fun h ↦ h.reindex eRow eCol⟩

/-- Set of message labels actually occurring in a candidate PDA `P₀`. -/
@[nolint defsWithUnderscore]
def usedLabels {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    (P₀ : Matrix row col (PDAEntry ι)) : Finset ι :=
  (Finset.univ : Finset (row × col)).biUnion fun jk ↦
    match P₀ jk.1 jk.2 with | .star => ∅ | .msg s => {s}

@[simp] theorem mem_usedLabels {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    {P₀ : Matrix row col (PDAEntry ι)} {s : ι} :
    s ∈ usedLabels P₀ ↔ ∃ j : row, ∃ k : col, P₀ j k = .msg s := by
  simp only [usedLabels, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
  constructor <;> rintro ⟨j, k, hjk⟩ <;> refine ⟨j, k, ?_⟩
  · cases h : P₀ j k <;> simp_all
  · simp [hjk]

theorem card_usedLabels_le {row col ι : Type*} [Fintype row] [Fintype col] [Fintype ι]
    [DecidableEq ι] (P₀ : Matrix row col (PDAEntry ι)) : #(usedLabels P₀) ≤ Fintype.card ι :=
  Finset.card_le_univ _

theorem card_usedLabels_pos {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    {K F Z : ℕ} {P₀ : Matrix row col (PDAEntry ι)} (hK : 0 < K) (hcol : Fintype.card col = K)
    (hrow : Fintype.card row = F)
    (hC1 : ∀ k : col, #(Finset.univ.filter fun j : row ↦ P₀ j k = .star) = Z) (hZF : Z < F) :
    0 < #(usedLabels P₀) := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (hcol ▸ hK)
  have hlt : #(Finset.univ.filter fun j : row ↦ P₀ j k = .star) < #(Finset.univ : Finset row) := by
    rw [hC1 k, Finset.card_univ, hrow]; exact hZF
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  cases hjk : P₀ j k with
  | star => simp [hjk] at hj
  | msg s => exact Finset.card_pos.mpr ⟨s, mem_usedLabels.mpr ⟨j, k, hjk⟩⟩

/-- Compresses a candidate PDA over `ι` onto `Fin #(usedLabels P₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def compressPDA {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    (P₀ : Matrix row col (PDAEntry ι)) : Matrix row col (PDAEntry (Fin #(usedLabels P₀))) :=
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (usedLabels P₀))
  Matrix.of fun j k ↦ match P₀ j k with
    | .star => .star
    | .msg s => if hs : s ∈ usedLabels P₀ then .msg (e ⟨s, hs⟩) else .star

theorem compressPDA_eq_star_iff {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    (P₀ : Matrix row col (PDAEntry ι)) (j : row) (k : col) :
    compressPDA P₀ j k = .star ↔ P₀ j k = .star := by
  cases h : P₀ j k with
  | star => simp [compressPDA, h]
  | msg s => simp [compressPDA, h, mem_usedLabels.mpr ⟨j, k, h⟩]

/-- Compressing a C1/C3 candidate array with `Z < F` yields a `(K, F, Z, #(usedLabels P₀))` PDA. -/
theorem isPDA_compressPDA {row col ι : Type*} [Fintype row] [Fintype col] [DecidableEq ι]
    {K F Z : ℕ} {P₀ : Matrix row col (PDAEntry ι)}
    (hK : 0 < K) (hF : 0 < F) (hZ : 0 < Z) (hcol : Fintype.card col = K)
    (hrow : Fintype.card row = F)
    (hC1 : ∀ k : col, #(Finset.univ.filter fun j : row ↦ P₀ j k = .star) = Z) (hZF : Z < F)
    (hC3 : ∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : ι),
      (j₁, k₁) ≠ (j₂, k₂) → P₀ j₁ k₁ = .msg s → P₀ j₂ k₂ = .msg s →
      j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P₀ j₁ k₂ = .star ∧ P₀ j₂ k₁ = .star) :
    IsPDA K F Z #(usedLabels P₀) (compressPDA P₀) := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (usedLabels P₀))
  refine ⟨hK, hF, hZ, card_usedLabels_pos hK hcol hrow hC1 hZF, hcol, hrow, fun k ↦ ?_,
    fun t ↦ ?_, fun j₁ j₂ k₁ k₂ t hne h1 h2 ↦ ?_⟩
  · convert hC1 k using 2; ext j; simp [compressPDA_eq_star_iff]
  · rcases ht' : e.symm t with ⟨s, hs⟩
    obtain ⟨j, k, hjk⟩ := mem_usedLabels.mp hs
    exact ⟨j, k, by simpa [compressPDA, hjk, hs] using (by rw [← ht', Equiv.apply_symm_apply] :
      e ⟨s, hs⟩ = t)⟩
  · cases hP1 : P₀ j₁ k₁ with
    | star => simp [compressPDA, hP1] at h1
    | msg s₁ =>
        cases hP2 : P₀ j₂ k₂ with
        | star => simp [compressPDA, hP2] at h2
        | msg s₂ =>
            have hs1 : e ⟨s₁, mem_usedLabels.mpr ⟨j₁, k₁, hP1⟩⟩ = t := by
              simpa [compressPDA, hP1, mem_usedLabels.mpr ⟨j₁, k₁, hP1⟩] using h1
            have hs2 : e ⟨s₂, mem_usedLabels.mpr ⟨j₂, k₂, hP2⟩⟩ = t := by
              simpa [compressPDA, hP2, mem_usedLabels.mpr ⟨j₂, k₂, hP2⟩] using h2
            have heq : s₁ = s₂ := congrArg Subtype.val (e.injective (hs1.trans hs2.symm))
            obtain ⟨hj, hk, ha, hb⟩ := hC3 j₁ j₂ k₁ k₂ s₁ hne hP1 (heq ▸ hP2)
            exact ⟨hj, hk, (compressPDA_eq_star_iff P₀ j₁ k₂).mpr ha,
              (compressPDA_eq_star_iff P₀ j₂ k₁).mpr hb⟩

theorem IsPDA.of_candidate {row col ι : Type*} [Fintype row] [Fintype col] [Fintype ι]
    [DecidableEq ι] {K F Z : ℕ} {P₀ : Matrix row col (PDAEntry ι)}
    (hK : 0 < K) (hF : 0 < F) (hZ : 0 < Z) (hcol : Fintype.card col = K)
    (hrow : Fintype.card row = F)
    (hC1 : ∀ k : col, #(Finset.univ.filter fun j : row ↦ P₀ j k = .star) = Z) (hZF : Z < F)
    (hC3 : ∀ (j₁ j₂ : row) (k₁ k₂ : col) (s : ι),
      (j₁, k₁) ≠ (j₂, k₂) → P₀ j₁ k₁ = .msg s → P₀ j₂ k₂ = .msg s →
      j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ P₀ j₁ k₂ = .star ∧ P₀ j₂ k₁ = .star) :
    ∃ (S : ℕ) (P : Matrix row col (PDAEntry (Fin S))),
      0 < S ∧ S ≤ Fintype.card ι ∧ (∀ j k, P j k = .star ↔ P₀ j k = .star) ∧
      IsPDA K F Z S P :=
  ⟨#(usedLabels P₀), compressPDA P₀, card_usedLabels_pos hK hcol hrow hC1 hZF,
    card_usedLabels_le P₀, compressPDA_eq_star_iff P₀,
    isPDA_compressPDA hK hF hZ hcol hrow hC1 hZF hC3⟩

/-- Explicit `F`-division `(K, M, N)` shared-link coded caching scheme generated by a
`(K, F, Z, S)` Placement Delivery Array over an additive commutative group `A`. -/
@[nolint defsWithUnderscore]
noncomputable def pdaSharedLinkScheme {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommGroup A] :
    SharedLinkScheme K N F col A :=
  let eRow : row ≃ Fin F := Fintype.equivFinOfCardEq hP.card_row
  let starRows (k : col) : Finset row := Finset.univ.filter fun j : row ↦ P j k = .star
  let eCache (k : col) : Fin (N * Z) ≃ Fin N × starRows k :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hP.card_star_col k])).symm
  { card_users := hP.card_col, pos_K := hP.pos_K, pos_N := hN, pos_F := hP.pos_F
    cacheSize := fun _ ↦ N * Z, place := fun k W i ↦ W (eCache k i).1 (eRow (eCache k i).2.1)
    broadcastLen := fun _ ↦ S
    deliver := fun d W s ↦
      ∑ jk ∈ Finset.univ.filter (fun jk : row × col ↦ P jk.1 jk.2 = .msg s),
        W (d jk.2) (eRow jk.1)
    decode := fun k d z b l ↦
      let j := eRow.symm l
      match h : P j k with
      | .star => z ((eCache k).symm (d k, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
      | .msg s =>
          let rem : Finset (row × col) := by
            classical exact (Finset.univ.filter (fun jk : row × col ↦
              P jk.1 jk.2 = .msg s)).erase (j, k)
          b s - ∑ jk ∈ rem,
            if h' : P jk.1 k = .star then
              z ((eCache k).symm (d jk.2, ⟨jk.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩))
            else 0
    decode_correct := fun W d k ↦ by
      ext l; exact c3_decode_eq P (fun j₁ j₂ k₁ k₂ s ↦ hP.c3) eRow W d k
        (fun n j' h' ↦ W (eCache k ((eCache k).symm (n, ⟨j', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h'⟩⟩))).1 (eRow (eCache k ((eCache k).symm (n, ⟨j',
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩))).2.1))
        (fun n j' h' ↦ by simp) l }

@[simp] theorem pdaSharedLinkScheme_cacheSize {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommGroup A] (k : col) :
    (pdaSharedLinkScheme hP hN (A := A)).cacheSize k = N * Z := by rfl

@[simp] theorem pdaSharedLinkScheme_broadcastLen {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommGroup A] (d : col → Fin N) :
    (pdaSharedLinkScheme hP hN (A := A)).broadcastLen d = S := by rfl

theorem pdaSharedLinkScheme_worstCaseLoad {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommGroup A] :
    (pdaSharedLinkScheme hP hN (A := A)).worstCaseLoad = (S : ℝ) / (F : ℝ) :=
  SharedLinkScheme.worstCaseLoad_eq_of_forall_eq _ fun _ ↦ rfl

/-- Every `(K, F, Z, S)` PDA realizes memory `(Z / F) * N` and load `S / F`. -/
theorem pdaSharedLinkScheme_realizes {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommGroup A] :
    (pdaSharedLinkScheme hP hN (A := A)).Realizes ((Z : ℝ) / (F : ℝ) * (N : ℝ))
      ((S : ℝ) / (F : ℝ)) := by
  have hF : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.pos_F.ne'
  refine ⟨by positivity, fun k ↦ ?_, by rw [pdaSharedLinkScheme_worstCaseLoad]⟩
  rw [pdaSharedLinkScheme_cacheSize, Nat.cast_mul]; exact le_of_eq (by field_simp)

/-- Exact shared-link achievability of `((Z / F) * N, S / F)` from any `(K, F, Z, S)` PDA. -/
theorem IsExactSharedLinkAchievable.of_isPDA {row col : Type*} [Fintype row] [Fintype col]
    {K F Z S : ℕ} {P : Matrix row col (PDAEntry (Fin S))} (hP : IsPDA K F Z S P)
    {N : ℕ} (hN : 0 < N) :
    IsExactSharedLinkAchievable K N ((Z : ℝ) / (F : ℝ) * (N : ℝ)) ((S : ℝ) / (F : ℝ)) :=
  IsExactSharedLinkAchievable.of_scheme (pdaSharedLinkScheme hP hN (A := ZMod 2))
    (pdaSharedLinkScheme_realizes hP hN)

/-! ### 3. Maddah-Ali--Niesen (MN) PDA, boundary disproof, and four-user example -/

/-- Candidate Maddah-Ali--Niesen PDA indexed by `t`-subsets of `Fin K` and `(t + 1)`-subsets. -/
@[nolint defsWithUnderscore]
def mnCandidatePDA (K t : ℕ) :
    Matrix {D : Finset (Fin K) // #D = t} (Fin K)
      (PDAEntry {S : Finset (Fin K) // #S = t + 1}) :=
  Matrix.of fun D k ↦
    if hk : k ∈ D.1 then .star
    else .msg ⟨insert k D.1, by rw [Finset.card_insert_of_notMem hk, D.2]⟩

@[simp] theorem mnCandidatePDA_eq_star_iff (K t : ℕ) (D : {D : Finset (Fin K) // #D = t})
    (k : Fin K) : mnCandidatePDA K t D k = .star ↔ k ∈ D.1 := by
  by_cases hk : k ∈ D.1 <;> simp [mnCandidatePDA, hk]

private theorem card_finset_card_eq (K t : ℕ) :
    Fintype.card {D : Finset (Fin K) // #D = t} = K.choose t := by
  let e : {D : Finset (Fin K) // #D = t} ≃ (Finset.univ : Finset (Fin K)).powersetCard t :=
    ⟨fun D ↦ ⟨D.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, D.2⟩⟩,
     fun D ↦ ⟨D.1, (Finset.mem_powersetCard.mp D.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private theorem mnCandidatePDA_card_star_col {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    #(Finset.univ.filter fun D : {D : Finset (Fin K) // #D = t} ↦
      mnCandidatePDA K t D k = .star) = (K - 1).choose (t - 1) := by
  have hbij : #(Finset.univ.filter fun D : {D : Finset (Fin K) // #D = t} ↦
      mnCandidatePDA K t D k = .star) = #((Finset.univ.erase k).powersetCard (t - 1)) := by
    refine Finset.card_bij (fun D _ ↦ D.1.erase k) (fun D hD ↦ ?_) (fun D₁ h1 D₂ h2 heq ↦ ?_)
      (fun E hE ↦ ?_)
    · have hkD := (mnCandidatePDA_eq_star_iff K t D k).mp (Finset.mem_filter.mp hD).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase k (Finset.subset_univ _),
        by rw [Finset.card_erase_of_mem hkD, D.2]⟩
    · have h1' := (mnCandidatePDA_eq_star_iff K t D₁ k).mp (Finset.mem_filter.mp h1).2
      have h2' := (mnCandidatePDA_eq_star_iff K t D₂ k).mp (Finset.mem_filter.mp h2).2
      ext x; have := congrArg (insert k ·) heq
      rw [Finset.insert_erase h1', Finset.insert_erase h2'] at this
      exact (congrArg (x ∈ ·) this).to_iff
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
      have hkE : k ∉ E := fun hk ↦ (Finset.mem_erase.mp (hsub hk)).1 rfl
      refine ⟨⟨insert k E, by
          rw [Finset.card_insert_of_notMem hkE, hcard]; exact Nat.sub_add_cancel ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mnCandidatePDA_eq_star_iff K t _ k).mpr (Finset.mem_insert_self k E)⟩,
        Finset.erase_insert hkE⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

private theorem mnCandidatePDA_c3 (K t : ℕ) {D₁ D₂ : {D : Finset (Fin K) // #D = t}}
    {k₁ k₂ : Fin K} {S : {S : Finset (Fin K) // #S = t + 1}} (hne : (D₁, k₁) ≠ (D₂, k₂))
    (h1 : mnCandidatePDA K t D₁ k₁ = .msg S) (h2 : mnCandidatePDA K t D₂ k₂ = .msg S) :
    D₁ ≠ D₂ ∧ k₁ ≠ k₂ ∧ mnCandidatePDA K t D₁ k₂ = .star ∧ mnCandidatePDA K t D₂ k₁ = .star := by
  by_cases hk1 : k₁ ∈ D₁.1; · simp [mnCandidatePDA, hk1] at h1
  by_cases hk2 : k₂ ∈ D₂.1; · simp [mnCandidatePDA, hk2] at h2
  simp only [mnCandidatePDA, Matrix.of_apply, hk1, hk2, ↓reduceDIte, PDAEntry.msg.injEq] at h1 h2
  have hs1 : insert k₁ D₁.1 = S.1 := congrArg Subtype.val h1
  have hs2 : insert k₂ D₂.1 = S.1 := congrArg Subtype.val h2
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    subst h; exact hne (Prod.ext (Subtype.ext (by
      rw [← Finset.erase_insert hk1, ← Finset.erase_insert hk2, hs1, hs2])) rfl)
  have hD_ne : D₁ ≠ D₂ := fun h ↦ by
    subst h
    exact (Finset.mem_insert.mp (hs2.symm ▸ hs1 ▸ Finset.mem_insert_self k₁ D₁.1)).elim hk_ne hk1
  exact ⟨hD_ne, hk_ne, (mnCandidatePDA_eq_star_iff K t D₁ k₂).mpr
    ((Finset.mem_insert.mp (hs1.symm ▸ hs2 ▸ Finset.mem_insert_self k₂ D₂.1)).resolve_left
      hk_ne.symm),
    (mnCandidatePDA_eq_star_iff K t D₂ k₁).mpr
      ((Finset.mem_insert.mp (hs2.symm ▸ hs1 ▸ Finset.mem_insert_self k₁ D₁.1)).resolve_left hk_ne)⟩

/-- Nonexistence of a `(K, K.choose K, (K - 1).choose (K - 1), K.choose (K + 1))` PDA because
`K.choose (K + 1) = 0` violates `0 < S`. -/
theorem not_exists_isPDA_mn_at_mu_eq_one (K : ℕ) :
    ¬ ∃ P : Matrix (Fin (K.choose K)) (Fin K) (PDAEntry (Fin (K.choose (K + 1)))),
      IsPDA K (K.choose K) ((K - 1).choose (K - 1)) (K.choose (K + 1)) P := fun ⟨_, hP⟩ ↦ by
  have hS : 0 < K.choose (K + 1) := hP.pos_S
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self K)] at hS; exact Nat.lt_irrefl 0 hS

/-- For `1 ≤ t < K`, there exists a `(K, K.choose t, (K - 1).choose (t - 1), K.choose (t + 1))`
Placement Delivery Array. -/
theorem exists_mn_isPDA {K t : ℕ} (ht : 1 ≤ t) (htK : t < K) :
    ∃ P : Matrix (Fin (K.choose t)) (Fin K) (PDAEntry (Fin (K.choose (t + 1)))),
      IsPDA K (K.choose t) ((K - 1).choose (t - 1)) (K.choose (t + 1)) P := by
  have hK : 0 < K := by omega
  let eRow := Fintype.equivFinOfCardEq (card_finset_card_eq K t)
  let eS := Fintype.equivFinOfCardEq (card_finset_card_eq K (t + 1))
  let P : Matrix (Fin (K.choose t)) (Fin K) (PDAEntry (Fin (K.choose (t + 1)))) :=
    Matrix.of fun j k ↦ (mnCandidatePDA K t (eRow.symm j) k).map eS
  refine ⟨P, hK, Nat.choose_pos htK.le, Nat.choose_pos (Nat.sub_le_sub_right htK.le 1),
    Nat.choose_pos htK, Fintype.card_fin K, Fintype.card_fin _, fun k ↦ ?_, fun s ↦ ?_, ?_⟩
  · exact (Finset.card_bij (fun j _ ↦ eRow.symm j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [P] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ hab ↦ eRow.symm.injective hab)
      (fun D hD ↦ ⟨eRow D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [P] using (Finset.mem_filter.mp hD).2⟩, by simp⟩)).trans
      (mnCandidatePDA_card_star_col ht k)
  · rcases hS' : eS.symm s with ⟨S, hS⟩
    obtain ⟨k, hkS⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    let D : {D : Finset (Fin K) // #D = t} :=
      ⟨S.erase k, by rw [Finset.card_erase_of_mem hkS, hS, Nat.add_sub_cancel]⟩
    have hmsg : mnCandidatePDA K t D k = .msg ⟨S, hS⟩ := by
      simp [mnCandidatePDA, Finset.notMem_erase k S, D, Finset.insert_erase hkS]
    exact ⟨eRow D, k, by
      simp [P, hmsg, show eS ⟨S, hS⟩ = s by rw [← hS', Equiv.apply_symm_apply]]⟩
  · intro j₁ j₂ k₁ k₂ s hne h1 h2
    simp only [Matrix.of_apply, PDAEntry.map_eq_msg_iff, P] at h1 h2
    obtain ⟨S₁, hS1, rfl⟩ := h1; obtain ⟨S₂, hS2, hS2eq⟩ := h2
    have hne' : (eRow.symm j₁, k₁) ≠ (eRow.symm j₂, k₂) := fun heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨hj', hk'⟩; exact hne (Prod.ext (eRow.symm.injective hj') hk')
    obtain ⟨hj, hk, hs1, hs2⟩ := mnCandidatePDA_c3 K t hne' hS1 (eS.injective hS2eq.symm ▸ hS2)
    exact ⟨fun eqj ↦ hj (congrArg eRow.symm eqj), hk, by simp [P, hs1], by simp [P, hs2]⟩

private lemma mn_ratios {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) :
    ((K - 1).choose (t - 1) : ℝ) / (K.choose t : ℝ) = (t : ℝ) / (K : ℝ) ∧
    (K.choose (t + 1) : ℝ) / (K.choose t : ℝ) = ((K : ℝ) - (t : ℝ)) / ((t : ℝ) + 1) := by
  have hK : 0 < K := by omega
  have hF_ne : (K.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htK).ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
  have h1 := Nat.add_one_mul_choose_eq (K - 1) (t - 1)
  rw [Nat.sub_add_cancel hK, Nat.sub_add_cancel ht, mul_comm K _, mul_comm (K.choose t) t] at h1
  have h1R : ((K - 1).choose (t - 1) : ℝ) * (K : ℝ) = (t : ℝ) * (K.choose t : ℝ) := by
    exact_mod_cast h1
  have h2R : (K.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = ((K : ℝ) - (t : ℝ)) * (K.choose t : ℝ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq K t)
    push_cast [Nat.cast_sub htK] at h2; linarith [h2]
  exact ⟨(div_eq_div_iff hF_ne hK_ne).mpr h1R, (div_eq_div_iff hF_ne ht1_ne).mpr h2R⟩

/-- Exact `K.choose t`-division shared-link scheme realizing `((t / K) * N, (K - t) / (t + 1))`
for `1 ≤ t < K`. -/
theorem exists_mn_sharedLinkScheme {K t N : ℕ} (ht : 1 ≤ t) (htK : t < K) (hN : 0 < N) :
    ∃ S : SharedLinkScheme K N (K.choose t) (Fin K) (ZMod 2),
      S.Realizes ((t : ℝ) / (K : ℝ) * (N : ℝ)) (((K : ℝ) - (t : ℝ)) / ((t : ℝ) + 1)) := by
  obtain ⟨P, hP⟩ := exists_mn_isPDA ht htK; obtain ⟨hr1, hr2⟩ := mn_ratios ht htK.le
  exact ⟨pdaSharedLinkScheme hP hN (A := ZMod 2),
    hr1 ▸ hr2 ▸ pdaSharedLinkScheme_realizes hP hN (A := ZMod 2)⟩

/-- Achievability of Maddah-Ali--Niesen memory-load tradeoff points for all `1 ≤ t ≤ K`. -/
theorem mn_sharedLink_achievable {K t N : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (hN : 0 < N) :
    IsExactSharedLinkAchievable K N ((t : ℝ) / (K : ℝ) * (N : ℝ))
      (((K : ℝ) - (t : ℝ)) / ((t : ℝ) + 1)) := by
  rcases eq_or_lt_of_le htK with rfl | hlt
  · have hK_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (t : ℝ) / (t : ℝ) * (N : ℝ) = (N : ℝ) by field_simp,
      show ((t : ℝ) - (t : ℝ)) / ((t : ℝ) + 1) = 0 by simp]
    exact isExactSharedLinkAchievable_full ht hN
  · obtain ⟨S, hS⟩ := exists_mn_sharedLinkScheme ht hlt hN
    exact IsExactSharedLinkAchievable.of_scheme S hS

/-- Explicit `6 × 4` Placement Delivery Array for `(K, F, Z, S) = (4, 6, 3, 4)`. -/
@[nolint defsWithUnderscore]
def example1PDA : Matrix (Fin 6) (Fin 4) (PDAEntry (Fin 4)) :=
  Matrix.of fun j k ↦ match j.1, k.1 with
    | 0, 0 => .star   | 0, 1 => .star   | 0, 2 => .msg 0 | 0, 3 => .msg 1
    | 1, 0 => .star   | 1, 1 => .msg 0 | 1, 2 => .star   | 1, 3 => .msg 2
    | 2, 0 => .star   | 2, 1 => .msg 1 | 2, 2 => .msg 2 | 2, 3 => .star
    | 3, 0 => .msg 0 | 3, 1 => .star   | 3, 2 => .star   | 3, 3 => .msg 3
    | 4, 0 => .msg 1 | 4, 1 => .star   | 4, 2 => .msg 3 | 4, 3 => .star
    | _, 0 => .msg 2 | _, 1 => .msg 3 | _, 2 => .star   | _, _ => .star

private def ex1Coords : Fin 4 → Fin 3 → Fin 6 × Fin 4
  | 0 => ![(0, 2), (1, 1), (3, 0)] | 1 => ![(0, 3), (2, 1), (4, 0)]
  | 2 => ![(1, 3), (2, 2), (5, 0)] | 3 => ![(3, 3), (4, 2), (5, 1)]
private lemma ex1_coords_mem : ∀ (j : Fin 6) (k s : Fin 4),
    example1PDA j k = .msg s → ∃ i : Fin 3, ex1Coords s i = (j, k) := by decide
private lemma ex1_coords_c3 : ∀ (s : Fin 4) (i₁ i₂ : Fin 3), i₁ ≠ i₂ →
    let p₁ := ex1Coords s i₁; let p₂ := ex1Coords s i₂
    p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 ∧ example1PDA p₁.1 p₂.2 = .star ∧
      example1PDA p₂.1 p₁.2 = .star := by decide

/-- `example1PDA` is a `(4, 6, 3, 4)` Placement Delivery Array. -/
theorem isPDA_example1PDA : IsPDA 4 6 3 4 example1PDA := by
  refine ⟨by decide, by decide, by decide, by decide, Fintype.card_fin 4, Fintype.card_fin 6,
    by decide, fun s ↦ ?_, fun j₁ j₂ k₁ k₂ s hne h1 h2 ↦ ?_⟩
  · fin_cases s <;> first
      | exact ⟨0, 2, rfl⟩ | exact ⟨0, 3, rfl⟩ | exact ⟨1, 3, rfl⟩ | exact ⟨3, 3, rfl⟩
  · obtain ⟨i₁, hi1⟩ := ex1_coords_mem j₁ k₁ s h1; obtain ⟨i₂, hi2⟩ := ex1_coords_mem j₂ k₂ s h2
    simpa only [hi1, hi2] using ex1_coords_c3 s i₁ i₂ fun eqi ↦ hne (hi1.symm.trans (eqi ▸ hi2))

/-- Explicit `6`-division `(4, 2, 4)` shared-link scheme generated by `example1PDA`. -/
@[nolint defsWithUnderscore]
noncomputable def example1Scheme : SharedLinkScheme 4 4 6 (Fin 4) (ZMod 2) :=
  pdaSharedLinkScheme isPDA_example1PDA (by decide)

/-- `example1Scheme` realizes memory `M = 2` and broadcast load `R = 2 / 3`. -/
theorem example1Scheme_realizes : example1Scheme.Realizes 2 ((2 : ℝ) / 3) := by
  refine ⟨by norm_num, fun _ ↦ ?_, ?_⟩
  · rw [example1Scheme, pdaSharedLinkScheme_cacheSize]; norm_num
  · rw [example1Scheme, pdaSharedLinkScheme_worstCaseLoad]; norm_num

end Papers.arxiv_2310_20239
