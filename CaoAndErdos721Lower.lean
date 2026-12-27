module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

/- The statements and API below are adapted from Formal Conjectures.
The finite averaging proof generalizes CubicTail by OurGoldbachProofs.
The final bridge reuses the Hales-Jewett argument from Erdos721Upper. -/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace Erdos721

/-- A nonconstant arithmetic progression of length `n` and color `b` in `[1,N]`.
Only positive lengths are used in the research targets. -/
def HasColorAP (f : ℕ → Bool) (b : Bool) (n N : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧
    ∀ i : ℕ, i < n → a + i * d ≤ N ∧ f (a + i * d) = b

/-- Every coloring has either a red three-term or a blue `k`-term progression.
Here `false` denotes red and `true` denotes blue. -/
def Forces (N k : ℕ) : Prop :=
  ∀ f : ℕ → Bool, HasColorAP f false 3 N ∨ HasColorAP f true k N

/-- Enlarging the interval preserves a progression. -/
theorem hasColorAP_mono {f : ℕ → Bool} {b : Bool} {n N M : ℕ}
    (hNM : N ≤ M) (h : HasColorAP f b n N) : HasColorAP f b n M :=
  match h with
  | ⟨a, d, ha, hd, hp⟩ =>
    ⟨a, d, ha, hd, fun i hi =>
      ⟨Nat.le_trans (hp i hi).1 hNM, (hp i hi).2⟩⟩

/-- Enlarging a forcing interval preserves its forcing property. -/
theorem forces_mono {N M k : ℕ} (hNM : N ≤ M) (h : Forces N k) : Forces M k :=
  fun f => (h f).elim
    (fun hr => Or.inl (hasColorAP_mono hNM hr))
    (fun hb => Or.inr (hasColorAP_mono hNM hb))

/-- Hunter's eventual lower bound, in a nonforcing-interval formulation.
The successor `N + 1` is intentional: failure at `N` means the least forcing
integer, when it exists, is at least `N + 1`. The cutoff excludes the
small-input singularities of `log(log k)`. -/
def HunterLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, ¬ Forces N k ∧
        Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ) /
          Real.log (Real.log (k : ℝ))) ≤ ((N + 1 : ℕ) : ℝ)

def CaoLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ N : ℕ, ¬ Forces N k ∧
      Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ ((N + 1 : ℕ) : ℝ)

namespace Cao

open Finset

variable {p : ℕ} [Fact p.Prime]

def hits (S A : Finset (ZMod p)) (r : ZMod p × ZMod p) : ℕ :=
  (S.filter fun x => x*r.1+r.2 ∈ A).card

lemma moments (S A : Finset (ZMod p)) :
    (∑ r, hits S A r) = p*S.card*A.card ∧
    (∑ r, hits S A r ^ 2) ≤ p*S.card*A.card + (S.card*A.card)^2 := by
  let f (x : ZMod p) (r : ZMod p × ZMod p) := if x*r.1+r.2 ∈ A then 1 else (0 : ℕ)
  have e (x : ZMod p) : ∑ r, f x r = p * A.card := by
    rw [Fintype.sum_prod_type]
    have h (a : ZMod p) : ∑ b, f x (a,b) = A.card := by
      change ∑ b, (if (Equiv.addLeft (x*a)) b ∈ A then 1 else (0 : ℕ)) = _
      rw [Equiv.sum_comp (Equiv.addLeft (x*a)) (fun z => if z ∈ A then 1 else (0 : ℕ))]
      simp
    simp [h, ZMod.card]
  have c (x y : ZMod p) : ∑ r, f x r * f y r ≤
      (if x = y then p * A.card else 0) + A.card^2 := by
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, ← e x]
      refine le_add_right (sum_le_sum fun r _ => ?_)
      unfold f
      split <;> simp
    rw [ite_eq_right h, zero_add, sq, ← card_product]
    have eq (r : ZMod p × ZMod p) : f x r * f y r =
        if (x*r.1+r.2, y*r.1+r.2) ∈ A ×ˢ A then 1 else 0 := by
      simp [f, ite_and]; split_ifs <;> rfl
    simp_rw [eq]
    rw [← card_filter]
    refine card_le_card_of_injOn (fun r => (x*r.1+r.2, y*r.1+r.2))
      (fun _ hr => (mem_filter.mp hr).2) ?_
    rintro ⟨a,b⟩ _ ⟨u,v⟩ _ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    change x*a+b = x*u+v at hx
    change y*a+b = y*u+v at hy
    have hu : a = u := mul_left_cancel₀ (sub_ne_zero.mpr h) (by
      linear_combination hx - hy)
    subst u
    exact Prod.ext rfl (add_left_cancel hx)
  have hh (r) : hits S A r = ∑ x ∈ S, f x r := card_filter _ _
  simp_rw [hh]
  constructor
  · rw [sum_comm]
    simp [e]
    ring
  simp_rw [sq (∑ x ∈ S, _), sum_mul_sum]
  rw [sum_comm]
  apply le_trans (b := ∑ x ∈ S, (p*A.card + S.card*A.card^2))
  · apply sum_le_sum
    intro x hx
    rw [sum_comm]
    refine (sum_le_sum fun y _ => c x y).trans ?_
    simp [sum_add_distrib, hx]
  simp
  exact le_of_eq (by ring)

lemma dev (S A : Finset (ZMod p)) (T : Finset (ZMod p × ZMod p)) (c d : ℕ)
    (h : ∀ r ∈ T, c + d*p*hits S A r ≤ d*S.card*A.card ∨
      c + d*S.card*A.card ≤ d*p*hits S A r) :
    T.card*c^2 ≤ d^2*p^3*S.card*A.card := by
  obtain ⟨h₁,h₂⟩ := moments S A
  have m : ∑ r, (hits S A r : ℤ) = (p:ℤ)*S.card*A.card := by exact_mod_cast h₁
  have n : ∑ r, (hits S A r : ℤ)^2 ≤ (p:ℤ)*S.card*A.card +
      ((S.card:ℤ)*A.card)^2 := by exact_mod_cast h₂
  let a := (d:ℤ)*p
  let b := (d:ℤ)*S.card*A.card
  let F r := (a*hits S A r - b)^2
  have g : ∑ _ ∈ T, (c:ℤ)^2 ≤ ∑ r, F r := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun _ _ _ => sq_nonneg _))
    intro r hr
    have H : (c:ℤ) + a*hits S A r ≤ b ∨ (c:ℤ) + b ≤ a*hits S A r := by
      unfold a b
      exact_mod_cast h r hr
    unfold F
    rcases H with H | H <;> nlinarith
  have e r : F r = a^2*(hits S A r : ℤ)^2 - 2*a*b*hits S A r + b^2 := by
    unfold F
    ring
  simp_rw [e] at g
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, m] at g
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod,
    ZMod.card, Nat.cast_mul] at g
  have z := mul_le_mul_of_nonneg_left n (sq_nonneg a)
  unfold a at z
  unfold a b at g
  zify
  linarith only [z,g]

lemma many (S A : Finset (ZMod p)) (hp : 4 ≤ p) (hs : 4*p ≤ S.card * A.card) :
    p^2 ≤ 2*(univ.filter fun r : ZMod p × ZMod p => r.1 ≠ 0 ∧ 0 < hits S A r).card := by
  let T := univ.filter fun r => hits S A r = 0
  have hsa : 0 < S.card*A.card := by omega
  have ht : 4*T.card ≤ p^2 := by
    have h := dev S A T (S.card*A.card) 1 (by
      intro r hr
      left
      simp [(mem_filter.mp hr).2])
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < p*(S.card*A.card) by positivity)
    linarith only [h, Nat.mul_le_mul_left (T.card*(S.card*A.card)) hs]
  let G := univ.filter fun r : ZMod p × ZMod p => r.1 ≠ 0 ∧ 0 < hits S A r
  let Z := ({0} : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p))
  have sub : univ ⊆ (T ∪ Z) ∪ G := by
    rintro ⟨u,v⟩ _
    by_cases h : u = 0 <;> simp [T,Z,G,h]
    omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  have j := card_union_le T Z
  have hz : Z.card = p := by simp [Z,ZMod.card]
  rw [card_univ,Fintype.card_prod,ZMod.card] at h
  change p^2 ≤ 2*G.card
  nlinarith

lemma few (S D H I : Finset (ZMod p)) (B : ℕ) (_hb : 0 < B)
    (hi : p ≤ 2*B*I.card) (hh : B*H.card ≤ 3*p)
    (hd : ∀ x ∈ D, ∀ y ∈ I, x+y ∈ H) :
    S.card * (univ.filter fun a : ZMod p =>
      8*S.card < B*(S.filter fun x => x*a ∈ D).card).card ≤ B^2*p := by
  let U := univ.filter fun a : ZMod p =>
    8*S.card < B*(S.filter fun x => x*a ∈ D).card
  have h := dev S H (U ×ˢ I) (5*p*S.card) B (by
    rintro ⟨a,b⟩ hr
    obtain ⟨ha,hb'⟩ := mem_product.mp hr
    have g : (S.filter fun x => x*a ∈ D).card ≤ hits S H (a,b) := by
      refine card_le_card fun x hx => ?_
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hd _ hy _ hb'⟩
    right
    have e := ((mem_filter.mp ha).2).le.trans (Nat.mul_le_mul_left B g)
    linarith only [Nat.mul_le_mul_left p e, Nat.mul_le_mul_left S.card hh])
  rw [card_product] at h
  by_cases hs : S.card = 0
  · simp [hs]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  change S.card * U.card ≤ B^2*p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 25*p^3*S.card by positivity)
  linarith only [Nat.mul_le_mul_left (2*B) h,
    Nat.mul_le_mul_left (25*U.card*p^2*S.card^2) hi,
    Nat.mul_le_mul_left (2*B^2*p^3*S.card) hh, Nat.zero_le (B^2*p^4*S.card)]

def survivors (D : Finset (ZMod p)) (L : ℕ) {n : ℕ} (t : Fin n → ZMod p) (d : ZMod p) :=
  ((range L).image fun j : ℕ => (j : ZMod p)*d).filter fun x => ∀ i, x*t i ∈ D

lemma greedySlope (I D H : Finset (ZMod p)) (B L W M : ℕ) (hwM : B^2 * W ≤ M) (hb : 0 < B)
    (hi : p ≤ 2*B*I.card) (hh : B*H.card ≤ 3*p)
    (hd : ∀ x ∈ D, ∀ y ∈ I, x+y ∈ H) (n : ℕ) :
    ∃ (t : Fin n → ZMod p) (b : ZMod p → ℕ),
      (∑ d, W^b d) ≤ 2^n*p ∧ ∀ d,
      (survivors D L t d).card ≤ M ∨
      ∃ g, g+b d = n ∧ B^g*(survivors D L t d).card ≤ 8^g*L := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, by simp [ZMod.card], fun d => .inr ⟨0, rfl, ?_⟩⟩
    simp only [pow_zero, one_mul]
    exact (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
  | succ n ih =>
    obtain ⟨t,b,hw,hs⟩ := ih
    let S := survivors D L t
    let R (a d : ZMod p) := (S d).filter fun x => x*a ∈ D
    let bad (a d : ZMod p) := M < (S d).card ∧ 8*(S d).card < B*(R a d).card
    let c (a d : ZMod p) := b d + if bad a d then 1 else 0
    have avg : (∑ a, ∑ d, W^c a d) ≤ ∑ _a : ZMod p, 2^(n+1)*p := by
      rw [sum_comm, sum_const, card_univ, ZMod.card, smul_eq_mul]
      calc
        _ ≤ ∑ d, W^b d * (2*p) := by
          apply sum_le_sum
          intro d _
          dsimp only [c]
          simp_rw [pow_add, ← mul_sum]
          apply Nat.mul_le_mul_left
          have hc : (univ.filter fun a => bad a d).card * W ≤ p := by
            by_cases h : M < (S d).card
            · have hq := (Nat.mul_le_mul_right _ h.le).trans (few (S d) D H I B hb hi hh hd)
              apply Nat.le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
              simp only [bad, h, true_and, R]
              rw [mul_comm _ W, ← mul_assoc]
              exact (Nat.mul_le_mul_right _ hwM).trans hq
            · simp [bad,h]
          simp_rw [apply_ite (fun i => W^i), pow_one, pow_zero]
          rw [sum_ite]
          have he := card_le_univ (univ.filter fun a => ¬bad a d)
          simp only [ZMod.card, sum_const, smul_eq_mul, mul_one] at he ⊢
          omega
        _ ≤ 2^n*p*(2*p) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hw
        _ = _ := by ring
    obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty avg
    refine ⟨Fin.cons a t,c a,ha,fun d => ?_⟩
    have he : survivors D L (n:=n+1) (Fin.cons a t) d = R a d := by
      ext
      simp [R,S,survivors,Fin.forall_fin_succ,and_comm,and_left_comm]
    rw [he]
    have hr : (R a d).card ≤ (S d).card := card_filter_le _ _
    by_cases h : M < (S d).card
    · obtain ⟨g,hg,hg'⟩ := (hs d).resolve_left (not_le.mpr h)
      change B^g*(S d).card ≤ _ at hg'
      right
      by_cases e : 8*(S d).card < B*(R a d).card
      · exact ⟨g, by simp [c,bad,h,e,← add_assoc,hg],
          (Nat.mul_le_mul_left _ hr).trans hg'⟩
      · refine ⟨g+1, by simp [c,bad,h,e]; omega, ?_⟩
        rw [pow_succ,pow_succ]
        rw [mul_assoc (B^g), mul_right_comm (8^g)]
        exact (Nat.mul_le_mul_left _ (le_of_not_gt e)).trans
          (by rw [mul_left_comm, mul_comm _ 8]; exact Nat.mul_le_mul_left _ hg')
    · exact .inl (hr.trans (le_of_not_gt h))

lemma slope (I D H : Finset (ZMod p)) {B L W M r n : ℕ}
    (hb : 0 < B) (hw : 0 < W) (hwM : B^2 * W ≤ M)
    (hpot : 2^r*p < W^n) (hcon : ∀ g : ℕ, r ≤ g+n → 8^g*L ≤ B^g*M)
    (h3 : L < p) (hi : p ≤ 2*B*I.card)
    (hh : B*H.card ≤ 3*p) (hd : ∀ x ∈ D, ∀ y ∈ I, x+y ∈ H)
    (hD : ∀ x ∈ I, ∀ y ∈ I, x-y ∈ D) :
    ∃ t : Fin r → ZMod p, ∀ a d : ZMod p, d ≠ 0 → ∀ z : Fin r → ZMod p,
      (((range L).image fun j : ℕ => a+(j:ZMod p)*d).filter
        fun x => ∀ i, x*t i - z i ∈ I).card ≤ M := by
  obtain ⟨t,b,hsum,hs⟩ := greedySlope I D H B L W M hwM hb hi hh hd r
  refine ⟨t,fun a d hd0 z => ?_⟩
  have ht : (survivors D L t d).card ≤ M := by
    rcases hs d with he|⟨g,hg,hg'⟩
    · exact he
    have hm : b d < n := by
      by_contra! e
      have u := (single_le_sum (f:=fun x => W^b x)
        (fun _ _ => Nat.zero_le _) (mem_univ d)).trans hsum
      exact hpot.not_ge ((Nat.pow_le_pow_right hw e).trans u)
    exact Nat.le_of_mul_le_mul_left (hg'.trans (hcon g (by omega))) (by positivity)
  let U := (range L).filter fun j : ℕ => ∀ i, (a+(j:ZMod p)*d)*t i - z i ∈ I
  rw [filter_image]
  apply le_trans card_image_le
  change U.card ≤ _
  by_cases e : U.Nonempty
  · let m := U.min' e
    have hm := (mem_filter.mp (U.min'_mem e)).2
    refine le_trans (card_le_card_of_injOn (fun j : ℕ => ((j-m:ℕ):ZMod p)*d) ?_ ?_) ht
    · intro j hj
      have hjm : m ≤ j := U.min'_le j hj
      obtain ⟨hj',hi'⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_image.mpr ⟨j-m,mem_range.mpr
        ((Nat.sub_le j m).trans_lt (mem_range.mp hj')),rfl⟩, fun i => ?_⟩
      have he := hD _ (hi' i) _ (hm i)
      change (a+(j:ZMod p)*d)*t i-z i-((a+(m:ZMod p)*d)*t i-z i) ∈ D at he
      simp only [Nat.cast_sub hjm]
      convert he using 1
      ring
    · intro j hj l hlx he
      have h1 : m ≤ j := U.min'_le j hj
      have h2 : m ≤ l := U.min'_le l hlx
      have h4 := (mem_range.mp (mem_filter.mp hj).1).trans h3
      have h5 := (mem_range.mp (mem_filter.mp hlx).1).trans h3
      have he' := congrArg ZMod.val (mul_right_cancel₀ hd0 he)
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he'
      omega
  · simp [not_nonempty_iff_eq_empty.mp e]

open Behrend in
lemma cap (u d : ℕ) (hu0 : 0 < u) (hd : 0 < d) (hl : (2*d)^u < p)
    (hp : p ≤ 2*(2*d)^u) :
    ∃ A : Finset (ZMod p), ThreeAPFree (A : Set (ZMod p)) ∧
      p ≤ 2 * 2^u * (u*d^2) * A.card := by
  obtain ⟨k,hk⟩ := exists_large_sphere u d
  let S := sphere u d k
  let U := S.image (Behrend.map (2*d-1))
  have hu : ∀ a ∈ U, 2*a < p := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hx' := Behrend.map_le_of_mem_box (sphere_subset_box hx)
    have hsum := Behrend.sum_eq (n:=u) (d:=d-1)
    rw [show 2*(d-1)+1 = 2*d-1 by omega] at hsum
    rw [hsum] at hx'
    have hm : (2*d-1)^u < p := (Nat.pow_le_pow_left (Nat.sub_le (2*d) 1) u).trans_lt hl
    omega
  have inj : ∀ {a b : ℕ}, a < p → b < p → (a:ZMod p) = b → a = b := by
    intro a b ha hb' h
    simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val h
  refine ⟨U.image fun a : ℕ => (a:ZMod p), ?_, ?_⟩
  · intro a ha b hb' c hc h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have hf : ThreeAPFree (U : Set ℕ) := threeAPFree_image_sphere
    have hu1 := hu x hx
    have hu2 := hu y hy
    have hu3 := hu z hz
    rw [← Nat.cast_add, ← Nat.cast_add] at h
    exact congrArg Nat.cast (hf hx hy hz (inj (by omega) (by omega) h))
  · have hi : Set.InjOn (Nat.cast : ℕ → ZMod p) U :=
      fun a ha b hb' => inj (by have := hu a ha; omega) (by have := hu b hb'; omega)
    rw [card_image_of_injOn hi]
    have hs : Set.InjOn (Behrend.map (2*d-1)) (S : Set (Fin u → ℕ)) := by
      apply Behrend.map_injOn.mono
      intro x hx i
      have := (mem_box.mp (sphere_subset_box hx)) i
      omega
    unfold U
    rw [card_image_of_injOn hs]
    have hh : d^u ≤ (sphere u d k).card * (u*d^2) := by
      have hp : (0 : ℝ) < ↑(u*d^2 : ℕ) := by positivity
      exact_mod_cast (div_le_iff₀ hp).mp hk
    calc
      p ≤ 2*(2*d)^u := hp
      _ = 2 * 2^u * d^u := by rw [mul_pow, mul_assoc]
      _ ≤ 2 * 2^u * ((sphere u d k).card * (u*d^2)) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring

omit [Fact p.Prime] in
lemma floorVolume {x y r : ℕ} (he : x+y=p) (hb : 2*r*y ≤ p) (hp : 0 < p) :
    p^r ≤ 2*x^r := by
  have aux (i : ℕ) : p*p^i ≤ p*x^i + i*y*p^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      have h := Nat.pow_le_pow_left (show x ≤ p by omega) i
      refine (Nat.mul_le_mul_right p ih).trans ?_
      linarith only [Nat.mul_le_mul_left (p*y) h, congrArg (p*x^i*·) he]
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [aux r,Nat.mul_le_mul_right (p^r) hb]

def interval (p m : ℕ) := (range m).image fun j : ℕ => (j : ZMod p)

lemma lengths {B r : ℕ} (hb : 0 < B) (hr : 0 < r) (hl : 2*r*B ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m*B ≤ p ∧ (interval p m).card = m ∧ p ≤ 2*B*m ∧
      p^r ≤ 2*B^r*m^r ∧ ∃ D H : Finset (ZMod p), B*H.card ≤ 3*p ∧
      (∀ x ∈ D, ∀ y ∈ interval p m, x+y ∈ H) ∧
      (∀ x ∈ interval p m, ∀ y ∈ interval p m, x-y ∈ D) := by
  let m := p/B
  have h : 2*B ≤ p := (Nat.mul_le_mul_right B (by omega : 2 ≤ 2*r)).trans hl
  have hu : B*m ≤ p := Nat.mul_div_le _ _
  have he : B*m + p % B = p := by rw [add_comm]; exact Nat.mod_add_div p B
  have hy := Nat.mod_lt p hb
  refine ⟨m, (Nat.le_div_iff_mul_le hb).mpr (by omega),
    (mul_comm _ _).trans_le hu,?_,by rw [mul_assoc]; omega,?_,?_⟩
  · have hm : m ≤ p := Nat.div_le_self _ _
    rw [interval,card_image_of_injOn,card_range]
    intro i hi j hj he
    have hval := congrArg ZMod.val he
    simp only [mem_coe,mem_range] at hi hj
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  · rw [mul_assoc, ← mul_pow]
    exact floorVolume he ((Nat.mul_le_mul_left _ hy.le).trans hl) (by omega)
  let I (n : ℕ) := (range n).image fun i : ℕ => (i : ZMod p)-m
  refine ⟨I (2*m),I (3*m),?_,?_,?_⟩
  · have hs : (I (3*m)).card ≤ 3*m := card_image_le.trans (card_range _).le
    refine (Nat.mul_le_mul_left B hs).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hu
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    rw [mem_range] at ha hb'
    refine mem_image.mpr ⟨a+b,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_add]
    ring
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    rw [mem_range] at ha hb'
    refine mem_image.mpr ⟨a+m-b,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_add]
    ring

lemma iterate {α β : Type} [DecidableEq α] (P : Finset α → Prop)
    (S : Finset α → Finset β) (D t : ℕ) (hd : 0 < D)
    (h0 : P ∅) (hs : (S ∅).card < 2^t)
    (step : ∀ C, P C → C.card < D*t → (S C).Nonempty →
      ∃ l, P (insert l C) ∧ D*(S (insert l C)).card ≤ (D-1)*(S C).card) :
    ∃ C, P C ∧ S C = ∅ := by
  have main (i : ℕ) (hi : i ≤ t) :
      ∃ C, P C ∧ C.card ≤ D*i ∧ 2^i*(S C).card ≤ (S ∅).card := by
    induction i with
    | zero => exact ⟨∅,h0,by simp⟩
    | succ i ih =>
      obtain ⟨C,hC,hc,h⟩ := ih (by omega)
      have ht := Nat.mul_le_mul_left D hi
      rw [Nat.mul_succ] at ht
      have aux (j : ℕ) (hj : j ≤ D) :
          ∃ E, P E ∧ E.card ≤ D*i+j ∧ (D+j)*(S E).card ≤ D*(S C).card := by
        induction j with
        | zero => exact ⟨C,hC,by simp [hc]⟩
        | succ j ij =>
          obtain ⟨E,hE,he,h'⟩ := ij (by omega)
          rcases eq_empty_or_nonempty (S E) with h₁|h₁
          · exact ⟨E,hE,by omega,by simp [h₁]⟩
          obtain ⟨l,hl,h₂⟩ := step E hE (by omega) h₁
          have h₄ : (S (insert l E)).card ≤ (S E).card :=
            Nat.le_of_mul_le_mul_left (h₂.trans (Nat.mul_le_mul_right _ (by omega))) hd
          refine ⟨_,hl,by have := card_insert_le l E; omega,?_⟩
          nlinarith only [h',h₂,h₄,Nat.mul_le_mul_left j h₄,
            congrArg (· * (S E).card) (show D-1+1 = D by omega)]
      obtain ⟨E,hE,he,h'⟩ := aux D le_rfl
      have g : 2*(S E).card ≤ (S C).card :=
        Nat.le_of_mul_le_mul_left (by linarith only [h']) hd
      refine ⟨_,hE,by rw [Nat.mul_succ]; exact he,?_⟩
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ g).trans h
  obtain ⟨C,hC,_,h⟩ := main t le_rfl
  refine ⟨_,hC,card_eq_zero.mp ?_⟩
  by_contra! h'
  have := Nat.mul_le_mul_left (2^t) (show 1 ≤ (S C).card by omega)
  omega

lemma shrink {α β : Type} [Fintype α] [Nonempty α] (S : Finset β)
    (h : S.Nonempty) (D : ℕ) (hd : 0 < D) (ok : α → Prop) (good : α → β → Prop)
    [DecidablePred ok] [∀ a b, Decidable (good a b)]
    (hg : ∀ x ∈ S, Fintype.card α ≤ D*(univ.filter fun l => ok l ∧ good l x).card) :
    ∃ l, ok l ∧ D*(S.filter fun x => ¬good l x).card ≤ (D-1)*S.card := by
  let G l := S.filter fun x => ok l ∧ good l x
  obtain ⟨l,_,hm⟩ := exists_max_image univ (fun l => (G l).card) univ_nonempty
  have u : S.card ≤ D*(G l).card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := α))
    have s := sum_le_sum hg
    rw [sum_const,nsmul_eq_mul,mul_comm,← mul_sum] at s
    have g := sum_le_sum hm
    rw [sum_const,nsmul_eq_mul,card_univ] at g
    simp only [G,card_filter,Nat.cast_id] at s g ⊢
    rw [sum_comm] at s
    linarith only [s,Nat.mul_le_mul_left D g]
  have hl : ok l := by
    by_contra hx
    simp [G,hx] at u
    exact h.ne_empty u
  refine ⟨l,hl,?_⟩
  simp [G,hl] at u
  linarith only [u,congrArg (D*·) (card_filter_add_card_filter_not (s := S) (good l)),
    congrArg (· * S.card) (show D-1+1 = D by omega)]

abbrev V (p r : ℕ) := Fin r → ZMod p
abbrev Label (p r : ℕ) := V p r × ZMod p × ZMod p

variable {r : ℕ}

def box (I : Finset (ZMod p)) : Finset (V p r) :=
  Fintype.piFinset fun _ => I

omit [Fact p.Prime] in
lemma volume (I : Finset (ZMod p)) : (box (r:=r) I).card = I.card^r := by
  simp [box, Fintype.card_piFinset]

def gap (p m : ℕ) : Finset (ZMod p) :=
  (range (4*m+1)).image fun i : ℕ => (i : ZMod p) - ↑(2*m : ℕ)

def avoid (C : Finset (Label p r)) (m : ℕ) : Finset (V p r) :=
  let F := C ×ˢ C ×ˢ box (r:=r) (gap p m)
  (F.image fun q => q.1.1 + q.1.1 - q.2.1.1 + q.2.2) ∪
    (F.image fun q i => (q.1.1 i + q.2.1.1 i - q.2.2 i) / 2)

def sep (C : Finset (Label p r)) (m : ℕ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
    a.1+c.1-b.1-b.1 ∈ box (gap p m) → a = b

lemma extend {C : Finset (Label p r)} {m : ℕ} (h2 : (2 : ZMod p) ≠ 0)
    (hc : sep C m) {l : Label p r} (hl : l.1 ∉ avoid C m) :
    sep (insert l C) m := by
  have neg {e : V p r} (he : e ∈ box (gap p m)) : -e ∈ box (gap p m) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨n,hn,h⟩ := mem_image.mp (Fintype.mem_piFinset.mp he i)
    simp only [mem_range] at hn
    refine mem_image.mpr ⟨4*m-n, mem_range.mpr (by omega), ?_⟩
    rw [Pi.neg_apply, ← h, Nat.cast_sub (by omega)]
    push_cast
    ring
  have e1 (a) (ha : a ∈ C) (b) (hb : b ∈ C) :
      l.1+b.1-a.1-a.1 ∉ box (gap p m) := by
    intro h
    apply hl
    exact mem_union.mpr (.inl (mem_image.mpr
      ⟨(a,b,_), mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,h⟩⟩, by dsimp; abel⟩))
  have e2 (a) (ha : a ∈ C) (b) (hb : b ∈ C) :
      a.1+b.1-l.1-l.1 ∉ box (gap p m) := by
    intro h
    apply hl
    refine mem_union.mpr (.inr (mem_image.mpr
      ⟨(a,b,_), mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,h⟩⟩, ?_⟩))
    funext i
    apply (div_eq_iff h2).mpr
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  intro a ha b hb c hc' h
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · rfl
  · rcases mem_insert.mp hc' with rfl|hz
    · exact False.elim (e2 b hb' b hb' (by convert neg h using 1; abel))
    · exact False.elim (e1 b hb' c hz h)
  · rcases mem_insert.mp hc' with rfl|hz
    · exact False.elim (e1 a ha' a ha' (by convert neg h using 1; abel))
    · exact False.elim (e2 a ha' c hz h)
  · rcases mem_insert.mp hc' with rfl|hz
    · rw [add_comm] at h
      exact False.elim (e1 b hb' a ha' h)
    · exact hc _ ha' _ hb' _ hz h

def tag (I P : Finset (ZMod p)) (t z : V p r) :=
  P.filter fun x => ∀ i, x*t i - z i ∈ I

lemma total (I P : Finset (ZMod p)) (t : V p r) :
    ∑ z, (tag I P t z).card = P.card*I.card^r := by
  simp only [tag,card_filter]
  rw [sum_comm]
  refine (sum_congr rfl (g := fun _ => I.card^r) ?_).trans (by simp)
  intro x _
  let e := Equiv.subLeft (fun i => x*t i)
  rw [← volume (r:=r),card_eq_sum_ones, ← sum_filter]
  refine sum_bij' (fun z _ => e z) (fun y _ => e.symm y) ?_ ?_
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _) (by simp)
  · exact fun _ h => Fintype.mem_piFinset.mpr (mem_filter.mp h).2
  · intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h : e (e.symm y) ∈ box I := by simpa using hy
    exact Fintype.mem_piFinset.mp h

lemma cost {B m J T : ℕ} {C : Finset (Label p r)}
    (hm : 0 < m) (hp : m*B ≤ p) (hc : C.card ≤ 16*J*T)
    (budget : 8*J*2*(16*J*T)^2*5^r ≤ B^r) :
    8*J*(avoid C m).card ≤ p^r := by
  have h : (avoid C m).card ≤ 2*C.card^2*(5*m)^r := by
    unfold avoid
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_product,card_product,volume]
    have g : (gap p m).card ≤ 5*m :=
      card_image_le.trans ((card_range _).trans_le (by omega))
    rw [← two_mul]
    exact le_trans (by ring_nf; exact le_rfl : _ ≤ 2*C.card^2*(gap p m).card^r)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _))
  refine (Nat.mul_le_mul_left _ h).trans ?_
  refine le_trans ?_ (Nat.pow_le_pow_left hp r)
  rw [mul_pow,mul_pow]
  calc
    _ = 8*J*2*C.card^2*5^r*m^r := by ring
    _ ≤ 8*J*2*(16*J*T)^2*5^r*m^r := by gcongr
    _ ≤ B^r*m^r := Nat.mul_le_mul_right _ budget
    _ = _ := mul_comm _ _

lemma rich {B U₀ J : ℕ} {I P : Finset (ZMod p)} {t : V p r} {E : Finset (V p r)}
    (hb : 0 < U₀) (hi : p^r ≤ 2*B^r*I.card^r)
    (hp : P.card = B^r*U₀) (ht : ∀ z, (tag I P t z).card ≤ U₀*J)
    (he : 8*J*E.card ≤ p^r) :
    p^r ≤ 8*J*(univ.filter fun z => z ∉ E ∧ U₀ ≤ 4*(tag I P t z).card).card := by
  let U := univ.filter fun z => U₀ ≤ 4*(tag I P t z).card
  have h : 4*(P.card*I.card^r) ≤ p^r*U₀+4*U₀*J*U.card := by
    rw [← total I P t, show p^r*U₀ = ∑ _ : V p r, U₀ by
      simp [V,ZMod.card]]
    unfold U
    rw [card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have := ht z
    split <;> simp <;> first | omega | nlinarith
  have hu : p^r ≤ 4*J*U.card := by
    rw [hp] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < U₀ by positivity)
    linarith only [h, Nat.mul_le_mul_right (U₀) hi]
  let G := univ.filter fun z => z ∉ E ∧ U₀ ≤ 4*(tag I P t z).card
  have hs : U ⊆ E ∪ G := by
    intro z hz
    by_cases e : z ∈ E
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, (mem_filter.mp hz).2⟩)
  change p^r ≤ 8*J*G.card
  linarith only [he,hu,Nat.mul_le_mul_left (8*J)
    ((card_le_card hs).trans (card_union_le _ _))]

lemma labels {U₀ J : ℕ} {I A P : Finset (ZMod p)} {t : V p r} {E : Finset (V p r)}
    (hp : 4 ≤ p) (ha : 16*p ≤ U₀*A.card)
    (hr : p^r ≤ 8*J*(univ.filter fun z => z ∉ E ∧ U₀ ≤ 4*(tag I P t z).card).card) :
    Fintype.card (Label p r) ≤ 16*J*(univ.filter fun l : Label p r =>
      (l.1 ∉ E ∧ l.2.1 ≠ 0) ∧ 0 < hits (tag I P t l.1) A l.2).card := by
  let G := univ.filter fun z => z ∉ E ∧ U₀ ≤ 4*(tag I P t z).card
  let F (l : Label p r) := (l.1 ∉ E ∧ l.2.1 ≠ 0) ∧ 0 < hits (tag I P t l.1) A l.2
  have h : G.card*p^2 ≤ 2*(univ.filter F).card := by
    rw [show G.card*p^2 = ∑ _ ∈ G, p^2 by simp,card_filter F,Fintype.sum_prod_type,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ G))
    apply sum_le_sum
    intro z hz
    obtain ⟨hz',hz''⟩ := (mem_filter.mp hz).2
    have hs : 4*p ≤ (tag I P t z).card*A.card := by
      linarith only [Nat.mul_le_mul_right A.card hz'',ha]
    simpa only [F,hz',not_false_eq_true,true_and,card_filter] using many _ _ hp hs
  simp only [Label,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  change p^r*(p*p) ≤ 16*J*(univ.filter F).card
  change p^r ≤ 8*J*G.card at hr
  linarith only [Nat.mul_le_mul_right (p^2) hr,Nat.mul_le_mul_left (8*J) h]

def red (m : ℕ) (A : Finset (ZMod p)) (t : V p r) (C : Finset (Label p r)) (x : ZMod p) :=
  ∃ l ∈ C, (∀ i, x*t i - l.1 i ∈ interval p m) ∧ x*l.2.1+l.2.2 ∈ A

lemma safe {m : ℕ} {A : Finset (ZMod p)} {C : Finset (Label p r)} (t : V p r)
    (ha : ThreeAPFree (A : Set (ZMod p))) (hs : sep C m) (hn : ∀ l ∈ C, l.2.1 ≠ 0)
    (x y z : ZMod p) (hx : red m A t C x) (hy : red m A t C y) (hz : red m A t C z)
    (e : x+z=y+y) : x=y := by
  obtain ⟨a,ha',h1,hx'⟩ := hx
  obtain ⟨b,hb,h2,hy'⟩ := hy
  obtain ⟨c,hc,h3,hz'⟩ := hz
  have h : a.1+c.1-b.1-b.1 ∈ box (gap p m) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨u,hu,eu⟩ := mem_image.mp (h1 i)
    obtain ⟨v,hv,ev⟩ := mem_image.mp (h2 i)
    obtain ⟨w,hw,ew⟩ := mem_image.mp (h3 i)
    rw [mem_range] at hu hv hw
    refine mem_image.mpr ⟨2*m+v+v-u-w,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,eu,ev,ew]
    simp only [Pi.sub_apply,Pi.add_apply]
    linear_combination -t i * e
  have e1 := hs a ha' b hb c hc h
  have e2 := hs c hc b hb a ha' (by rwa [add_comm])
  subst a c
  exact mul_right_cancel₀ (hn _ hb) (add_right_cancel
    (ha hx' hy' hz' (by linear_combination b.2.1 * e)))

def modAP (p : ℕ) (a d : ZMod p) (L : ℕ) :=
  (range L).image fun j : ℕ => a + (j:ZMod p)*d

lemma modAP_card {a d : ZMod p} {L : ℕ} (hd : d ≠ 0) (hl : L < p) :
    (modAP p a d L).card = L := by
  rw [modAP,card_image_of_injOn,card_range]
  intro i hi j hj he
  have h := congrArg ZMod.val (mul_right_cancel₀ hd (add_left_cancel he))
  simp only [mem_coe,mem_range] at hi hj
  rwa [ZMod.val_natCast_of_lt (hi.trans hl),ZMod.val_natCast_of_lt (hj.trans hl)] at h

lemma board {k L : ℕ} (hk : 3 ≤ k) (hL : L ≤ k) (R : ZMod p → Prop)
    (hr : ∀ x y z, R x → R y → R z → x+z=y+y → x=y)
    (hh : ∀ a d : ZMod p, d ≠ 0 → ∃ x ∈ modAP p a d L, R x) :
    ¬ Forces (p-1) k := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have nz (d : ℕ) (hd : 0 < d) (hl : d < p) : (d : ZMod p) ≠ 0 :=
    fun he => hl.not_ge (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp he))
  intro H
  rcases H (fun n => decide (¬ R n)) with ⟨a,d,_,hd,h⟩ | ⟨a,d,_,hd,h⟩
  · have f (i : ℕ) (hi : i < 3) : R ↑(a+i*d) := by simpa using (h i hi).2
    have e := hr _ _ _ (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide))
      (by push_cast; ring)
    have := (h 1 (by decide)).1
    apply nz d hd (by omega)
    push_cast at e
    linear_combination -e
  · have := (h 1 (by omega)).1
    obtain ⟨x,hx,hR⟩ := hh a d (nz d hd (by omega))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    have hn : ¬ R ↑(a+j*d) := by simpa using (h j (by omega)).2
    exact hn (by simpa using hR)

lemma cover {B m T U₀ J : ℕ} (A : Finset (ZMod p)) (t : V p r)
    (hU : 0 < U₀) (hJ : 0 < J) (hp : 4 ≤ p) (hL : B^r*U₀ < p)
    (hm : 0 < m) (hmp : m*B ≤ p) (hi : p^r ≤ 2*B^r*(interval p m).card^r)
    (ha : 16*p ≤ U₀*A.card) (hc : 8*J*2*(16*J*T)^2*5^r ≤ B^r) (hs : p^2 < 2^T)
    (ht : ∀ a d : ZMod p, d ≠ 0 → ∀ z, (tag (interval p m) (modAP p a d (B^r*U₀)) t z).card
      ≤ U₀*J) :
    ∃ C, (sep C m ∧ ∀ l ∈ C, l.2.1 ≠ 0) ∧
      ∀ a d : ZMod p, d ≠ 0 → ∃ x ∈ modAP p a d (B^r*U₀), red m A t C x := by
  let P (q : ZMod p × ZMod p) := modAP p q.1 q.2 (B^r*U₀)
  let W (l : Label p r) (q) := 0 < hits (tag (interval p m) (P q) t l.1) A l.2
  let S (C : Finset (Label p r)) := univ.filter fun q : ZMod p × ZMod p => q.2 ≠ 0 ∧ ∀ l ∈ C, ¬W l q
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro e
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h0 : (S ∅).card < 2^T := by
    refine (card_filter_le _ _).trans_lt ?_
    simpa [ZMod.card,sq] using hs
  obtain ⟨C,hC,h⟩ := iterate (fun C => sep C m ∧ ∀ l ∈ C, l.2.1 ≠ 0)
    S (16*J) T (by positivity) (by simp [sep]) h0 (by
      intro C hC hsize hne
      let ok (l : Label p r) := l.1 ∉ avoid C m ∧ l.2.1 ≠ 0
      have he := cost hm hmp hsize.le hc
      obtain ⟨l,hl,hstep⟩ := shrink (S C) hne (16*J) (by positivity) ok W (by
        intro q hq
        have hd := (mem_filter.mp hq).2.1
        have hP : (P q).card = B^r*U₀ := modAP_card hd hL
        exact labels hp ha (rich hU hi hP (ht _ _ hd) he))
      refine ⟨l, ⟨extend h2 hC.1 hl.1, ?_⟩, (Nat.mul_le_mul_left _ (card_le_card ?_)).trans hstep⟩
      · intro r hr
        rcases mem_insert.mp hr with rfl|hr'
        · exact hl.2
        · exact hC.2 r hr'
      · intro q hq
        obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,h₂,fun r hr => h₃ r (mem_insert_of_mem hr)⟩,
          h₃ l (mem_insert_self _ _)⟩)
  refine ⟨C,hC,fun a d hd => ?_⟩
  have g : ∃ l ∈ C, W l (a,d) := by
    by_contra! hn
    have hm' : (a,d) ∈ S C := mem_filter.mpr ⟨mem_univ _,hd,hn⟩
    simp [h] at hm'
  obtain ⟨l,hl,hw⟩ := g
  obtain ⟨x,hx⟩ := card_pos.mp hw
  obtain ⟨h1,h2'⟩ := mem_filter.mp hx
  exact ⟨x,(mem_filter.mp h1).1,l,hl,(mem_filter.mp h1).2,h2'⟩

/- The progression length is B^r U, the hit ceiling is U J.
Here r = 24 n and the Behrend sphere has dimension 8 n. -/

def q (n : ℕ) := (8*n+1)*(8*n)

lemma sizeBounds (n : ℕ) (hn : 10 ≤ n) :
    (2^20)^(24*n)*2^(40*n) = (2:ℕ)^(520*n) ∧
    (2:ℕ)^(520*n) < 2^q n ∧
    2*(24*n)*2^20 ≤ (2:ℕ)^(520*n) ∧
    (2^20)^2*2^(100*n) ≤ (2:ℕ)^(40*n)*2^(90*n) ∧
    2^(24*n)*(2*2^q n) < ((2:ℕ)^(100*n))^n ∧
    (2*2^q n)^2 < (2:ℕ)^(256*n^2) := by
  have hn2 := Nat.mul_le_mul_right n hn
  unfold q
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    congr 1
    omega
  · apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · calc
      _ ≤ 2^6*2^n*2^20 := by
        have := Nat.lt_two_pow_self (n:=n)
        omega
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_succ',← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · rw [← pow_succ',← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith

lemma contract (n g : ℕ) (hg : 24*n ≤ g+n) :
    8^g*((2^20)^(24*n)*2^(40*n)) ≤ ((2:ℕ)^20)^g*(2^(40*n)*2^(90*n)) := by
  rw [show (8 : ℕ) = 2^3 by decide]
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma budget (n : ℕ) (hn : 10 ≤ n) :
    8*2^(90*n)*2*(16*2^(90*n)*(256*n^2))^2*5^(24*n) ≤ ((2:ℕ)^20)^(24*n) := by
  have hT : 256*n^2 ≤ 2^(10*n) := by
    rw [show (256:ℕ) = 2^8 by decide]
    apply (Nat.mul_le_mul_left (2^8) (Nat.pow_le_pow_left
      (Nat.lt_two_pow_self (n:=n)).le 2)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^3*2^(90*n)*2^1*(2^4*2^(90*n)*2^(10*n))^2*(2^3)^(24*n) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ hT) 2)) (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma capLoss (n : ℕ) (hn : 10 ≤ n) :
    16*(2*2^(8*n)*(8*n*(2^(8*n))^2)) ≤ (2:ℕ)^(40*n) := by
  calc
    _ ≤ 2^4*(2^1*2^(8*n)*(2^3*2^n*(2^(8*n))^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=n)).le)))
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma primeBoard {n k : ℕ} (hn : 10 ≤ n) (hk : 3 ≤ k) (hL : 2^(520*n) ≤ k)
    (hl : 2^q n < p) (hu : p ≤ 2*2^q n) : ¬ Forces (p-1) k := by
  obtain ⟨he,hq,hb,hw,hpot,hs⟩ := sizeBounds n hn
  have hLp := he.trans_lt (hq.trans hl)
  have hbig := hb.trans (hq.trans hl).le
  have hp : 4 ≤ p := by omega
  have eq : (2*2^(8*n))^(8*n) = (2:ℕ)^q n := by
    rw [← pow_succ',← pow_mul,q]
  obtain ⟨A,hA,ha⟩ := cap (8*n) (2^(8*n)) (by omega) (by positivity)
    (eq.trans_lt hl) (hu.trans_eq (by rw [eq]))
  have hcap : 16*p ≤ 2^(40*n)*A.card := by
    refine (Nat.mul_le_mul_left _ ha).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (capLoss n hn)
  obtain ⟨m,hm,hmp,hi,hi',hv,D,H,hh,hd,hD⟩ :=
    lengths (by decide : 0 < 2^20) (by omega : 0 < 24*n) hbig
  rw [← hi] at hi' hv
  obtain ⟨t,ht⟩ := slope _ D H (by decide) (by positivity) hw
    ((Nat.mul_le_mul_left _ hu).trans_lt hpot) (contract n) hLp hi' hh hd hD
  obtain ⟨C,⟨h₁,h₂⟩,h₃⟩ := cover A t (by positivity) (by positivity) hp hLp hm hmp hv
    hcap (budget n hn) ((Nat.pow_le_pow_left hu 2).trans_lt hs) ht
  exact board hk (he.trans_le hL) _ (safe t hA h₁ h₂) h₃

lemma scale (k : ℕ) (hk : 2^5200 ≤ k) :
    ∃ n : ℕ, 10 ≤ n ∧ 2^(520*n) ≤ k ∧ k < 2^(572*n) := by
  have h₀ : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hk)
  have ha := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  clear hk
  let n := Nat.log 2 k / 520
  have hn : 10 ≤ n := by omega
  refine ⟨n,hn,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (by omega : 520*n ≤ Nat.log 2 k)).trans
      (Nat.pow_log_le_self _ h₀)
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

lemma realBound {n k P : ℕ} (hk : 3 ≤ k) (hU : k < 2^(572*n)) (hP : 2^q n < P) :
    Real.exp (1/6000 * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ (P : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := Real.log_nonneg hk1
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h : (k:ℝ) < 2^(572*n) := by exact_mod_cast hU
  have h' := Real.log_lt_log (by linarith) h
  rw [Real.log_pow] at h'
  push_cast at h'
  have g : (2:ℝ)^q n < P := by exact_mod_cast hP
  have g' := Real.log_lt_log (by positivity) g
  rw [Real.log_pow,q] at g'
  push_cast at g'
  have hp : (0:ℝ) < P := lt_trans (by positivity) g
  apply le_trans _ (Real.exp_log hp).le
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ g'.le
  calc
    _ ≤ 1/6000 * (572*(n:ℝ)*Real.log 2)^2 := by gcongr
    _ = ((572:ℝ)^2 / 6000 * n^2) * Real.log 2 * Real.log 2 := by ring
    _ ≤ ((572:ℝ)^2 / 6000 * n^2) * Real.log 2 :=
      mul_le_of_le_one_right (by positivity) h₂'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ h₂.le
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma smallCut (m : ℕ) (hm : 2 ≤ m) : 3 ≤ (2:ℕ)^m :=
  (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hm)

lemma cutoff : 3 ≤ (2:ℕ)^5200 := smallCut 5200 (by decide)

end Cao

theorem cao_explicit (k : ℕ) (hk : 2^5200 ≤ k) :
    ∃ N : ℕ, ¬ Forces N k ∧
      Real.exp (1/6000 * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨n,hn,hL,hU⟩ := Cao.scale k hk
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^Cao.q n) (by positivity)
  let : Fact p.Prime := ⟨hp⟩
  have hk3 := Cao.cutoff.trans hk
  refine ⟨p-1,Cao.primeBoard hn hk3 hL hl hu,?_⟩
  rw [Nat.sub_add_cancel hp.pos]
  exact Cao.realBound hk3 hU hl

theorem cao_quadratic_log_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, ¬ Forces N k ∧
        Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ ((N + 1 : ℕ) : ℝ) :=
  ⟨1/6000, by norm_num, 2^5200, Cao.cutoff, cao_explicit⟩

theorem cao_lower_bound : CaoLowerBound := cao_quadratic_log_lower

lemma loglog_ge_one (k m : ℕ) (hm : 4 ≤ m) (hk : 2^m ≤ k) :
    1 ≤ Real.log (Real.log (k:ℝ)) := by
  have h : (2:ℝ)^4 ≤ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      hm).trans hk
  have g := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at g
  push_cast at g
  have he : Real.exp 1 ≤ Real.log (k:ℝ) := by
    linarith [Real.exp_one_lt_d9,Real.log_two_gt_d9]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he

theorem erdos_721.lower_bound : HunterLowerBound := by
  refine ⟨1/6000, by norm_num, 2^5200, Cao.cutoff, fun k hk => ?_⟩
  obtain ⟨N,hN,h⟩ := cao_explicit k hk
  exact ⟨N,hN,le_trans (Real.exp_le_exp.mpr
    (div_le_self (by positivity) (loglog_ge_one k 5200 (by decide) hk))) h⟩

theorem erdos_721_lower_bound : HunterLowerBound := erdos_721.lower_bound

theorem superpolynomial_lower :
    ∀ d : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∃ N : ℕ, ¬ Forces N k ∧ k ^ d < N + 1 := by
  intro d
  obtain ⟨c,hc,K,hK,F⟩ := cao_quadratic_log_lower
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp ((d:ℝ)/c))
  refine ⟨max K M,fun k hk => ?_⟩
  obtain ⟨N,hN,h⟩ := F k ((le_max_left _ _).trans hk)
  have hk3 := hK.trans ((le_max_left K M).trans hk)
  have hk1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have he := hM.trans_le (show (M:ℝ) ≤ k by exact_mod_cast (le_max_right K M).trans hk)
  have hg := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp,div_lt_iff₀ hc] at hg
  have hp : (0:ℝ) < k := by linarith
  have hpow : (k:ℝ)^d < Real.exp (c * Real.log (k:ℝ)^2) := by
    rw [← Real.exp_log (pow_pos hp d),Real.log_pow,Real.exp_lt_exp]
    linarith only [mul_lt_mul_of_pos_right hg (Real.log_pos hk1)]
  refine ⟨N,hN,?_⟩
  exact_mod_cast hpow.trans_le h

end Erdos721

section Definitions

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end Definitions

namespace Green14

open Set

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. Matches `FormalConjectures/GreensOpenProblems/14.lean`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14

namespace Erdos721

private lemma ap_finset_witness {N l a d : ℕ} (hd : 0 < d) (coloring : Set.Icc 1 N → Fin 2)
    (b : Fin 2)
    (hl : ∀ i : ℕ, i < l → ∃ hmem : a + i * d ∈ Set.Icc 1 N, coloring ⟨a + i * d, hmem⟩ = b) :
    ∃ s : Finset (Set.Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧
      ∀ x ∈ s, coloring x = b := by
  let val (i : Fin l) : ℕ := a + i.val * d
  let pt (i : Fin l) : Set.Icc 1 N := ⟨val i, (hl i.val i.isLt).1⟩
  have hinj : Function.Injective val := by
    intro i j hij
    have hmul : i.val * d = j.val * d := by dsimp only [val] at hij; omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  let s : Finset (Set.Icc 1 N) := Finset.univ.image pt
  have hs_eq : ({(z : ℕ) | z ∈ s} : Set ℕ) = Set.range val := by
    ext z
    simp only [Set.mem_ofPred_eq, s, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨pt i, ⟨i, rfl⟩, rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [hs_eq]
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, hinj.encard_image]
      simp
    · ext z
      simp only [Set.mem_range, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hl i.val i.isLt).2

private lemma mixedMonoAPGuaranteeSet_nonempty (k : ℕ) (hk : 3 ≤ k) :
    (Green14.mixedMonoAPGuaranteeSet 3 k).Nonempty := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N : ℕ := 1 + Fintype.card ι * (k - 1)
  refine ⟨N, ?_⟩
  intro coloring
  have hsum_mem : ∀ v : ι → Fin k, 1 + ∑ i : ι, (v i).val ∈ Set.Icc 1 N := by
    intro v
    refine ⟨by omega, ?_⟩
    have hle : ∑ i : ι, (v i).val ≤ ∑ _i : ι, (k - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (v i).isLt
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    dsimp only [N]
    omega
  let C : (ι → Fin k) → Fin 2 := fun v => coloring ⟨1 + ∑ i : ι, (v i).val, hsum_mem v⟩
  obtain ⟨l, c, hl⟩ := hι C
  let S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let d : ℕ := S.card
  let a : ℕ := 1 + ∑ i ∈ Finset.univ.filter (fun i => l.idxFun i ≠ none),
    ((l.idxFun i).map Fin.val).getD 0
  have hd_pos : 0 < d := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hline_sum : ∀ x : Fin k, 1 + ∑ i : ι, (l x i).val = a + x.val * d := by
    intro x
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (fun i => l.idxFun i = none) (fun i => (l x i).val)
    have hS_sum : ∑ i ∈ S, (l x i).val = x.val * d := by
      have hc : ∀ i ∈ S, (l x i).val = x.val := by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [Combinatorics.Line.apply_none l x i hi']
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hSc_sum :
        ∑ i ∈ Finset.univ.filter (fun i => l.idxFun i ≠ none), (l x i).val =
          ∑ i ∈ Finset.univ.filter (fun i => l.idxFun i ≠ none),
            ((l.idxFun i).map Fin.val).getD 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp (Finset.mem_filter.mp hi).2
      simp [Combinatorics.Line.coe_apply, ← hy]
    change ∑ i ∈ S, (l x i).val +
        ∑ i ∈ Finset.univ.filter (fun i => l.idxFun i ≠ none), (l x i).val =
      ∑ i : ι, (l x i).val at hsp
    rw [hS_sum, hSc_sum] at hsp
    dsimp only [a]
    omega
  have hall_k : ∀ j : ℕ, j < k →
      ∃ hmem : a + j * d ∈ Set.Icc 1 N, coloring ⟨a + j * d, hmem⟩ = c := by
    intro j hj
    let x : Fin k := ⟨j, hj⟩
    have hEq : 1 + ∑ i : ι, (l x i).val = a + j * d := hline_sum x
    have hmem : a + j * d ∈ Set.Icc 1 N := hEq ▸ hsum_mem (l x)
    refine ⟨hmem, ?_⟩
    have hcol : C (l x) = c := hl x
    dsimp only [C] at hcol
    have hsub : (⟨a + j * d, hmem⟩ : Set.Icc 1 N) = ⟨1 + ∑ i : ι, (l x i).val, hsum_mem (l x)⟩ :=
      Subtype.ext hEq.symm
    rw [hsub]
    exact hcol
  fin_cases c
  · exact Or.inl (ap_finset_witness hd_pos coloring 0 (fun j hj => hall_k j (by omega)))
  · exact Or.inr (ap_finset_witness hd_pos coloring 1 hall_k)

private lemma hasColorAP_of_isAPOfLength {N l : ℕ} (hl : 2 ≤ l) {f : ℕ → Bool} {b : Bool}
    {s : Finset (Set.Icc 1 N)} (hs : ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l)
    (hcol : ∀ x ∈ s, f x.val = b) :
    HasColorAP f b l N := by
  rcases hs with ⟨a, d, hcard, hset⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
      rw [hset]
      rintro _ ⟨n, _, rfl⟩
      simp
    have hc1 : ENat.card ({(s' : ℕ) | s' ∈ s} : Set ℕ) ≤ 1 := by
      rw [ENat.card_coe_set_eq]
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    rw [hcard] at hc1
    have : l ≤ 1 := by exact_mod_cast hc1
    omega
  have hmem_of : ∀ i < l, ∃ z ∈ s, (z : ℕ) = a + i * d := by
    intro i hi
    have h1 : a + i * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    simpa using h1
  obtain ⟨z0, _, hz0⟩ := hmem_of 0 (by omega)
  have ha1 : 1 ≤ a := by have := z0.property.1; omega
  refine ⟨a, d, ha1, hd_pos, fun i hi => ?_⟩
  obtain ⟨z, hzs, hz⟩ := hmem_of i hi
  exact ⟨by have := z.property.2; omega, by rw [← hz]; exact hcol z hzs⟩

/-- Bridge from `Green14.mixedMonoAPGuaranteeSet 3 k` to `Erdos721.Forces N k`. -/
theorem forces_of_mem_guaranteeSet {N k : ℕ} (hk : 2 ≤ k)
    (hN : N ∈ Green14.mixedMonoAPGuaranteeSet 3 k) : Forces N k := by
  intro f
  let coloring : Set.Icc 1 N → Fin 2 := fun x => if f x.val then 1 else 0
  rcases hN coloring with ⟨s, hs, h0⟩ | ⟨s, hs, h1⟩
  · left
    refine hasColorAP_of_isAPOfLength (by omega) hs fun x hx => ?_
    have hcx := h0 x hx
    dsimp only [coloring] at hcx
    cases hfx : f x.val
    · rfl
    · simp [hfx] at hcx
  · right
    refine hasColorAP_of_isAPOfLength hk hs fun x hx => ?_
    have hcx := h1 x hx
    dsimp only [coloring] at hcx
    cases hfx : f x.val
    · simp [hfx] at hcx
    · rfl

/-- For every `k ≥ 3`, the canonical van der Waerden number `Green14.W 3 k` forces `(3, k)`. -/
theorem forces_W (k : ℕ) (hk : 3 ≤ k) : Forces (Green14.W 3 k) k :=
  forces_of_mem_guaranteeSet (by omega) (Nat.sInf_mem (mixedMonoAPGuaranteeSet_nonempty k hk))

theorem cao_W_explicit (k : ℕ) (hk : 2^5200 ≤ k) :
    Real.exp (1/6000 * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ (Green14.W 3 k : ℝ) := by
  obtain ⟨N,hN,h⟩ := cao_explicit k hk
  have hs : N + 1 ≤ Green14.W 3 k :=
    Nat.succ_le_of_lt (lt_of_not_ge (fun hle =>
      hN (forces_mono hle (forces_W k (Cao.cutoff.trans hk)))))
  exact h.trans (by exact_mod_cast hs)

theorem cao_W_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ (Green14.W 3 k : ℝ) :=
  ⟨1/6000, by norm_num, 2^5200, Cao.cutoff, cao_W_explicit⟩

end Erdos721
