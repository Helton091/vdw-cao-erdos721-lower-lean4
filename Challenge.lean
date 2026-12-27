module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Explicit Quadratic-Log Lower Bound for Off-Diagonal van der Waerden Numbers `W(3, k)` & Erdős Problem 721

Palomar challenge specification matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/721.lean` and `FormalConjectures/GreensOpenProblems/14.lean`)
character-for-character:

1. `Erdos721.erdos_721.lower_bound`: Exact verbatim `Erdos721.HunterLowerBound` target from
   `FormalConjectures/ErdosProblems/721.lean`.
2. `Erdos721.cao_explicit`: Explicit quadratic-log lower bound
   `exp(1/6000 * (log k)^2) ≤ N + 1` with `¬ Forces N k` for all `k ≥ 2^5200`.
3. `Erdos721.cao_quadratic_log_lower` and `Erdos721.cao_lower_bound`: Existential quadratic-log
   lower bound in the `Erdos721.Forces` formulation.
4. `Erdos721.superpolynomial_lower`: Unconditional superpolynomial lower bound
   `∀ d, ∃ K, ∀ k ≥ K, ∃ N, ¬ Forces N k ∧ k ^ d < N + 1`.
5. `Erdos721.cao_W_explicit` and `Erdos721.cao_W_lower`: Direct Hales–Jewett bridge into the
   verbatim `Green14.W 3 k` definition, proving
   `∀ k ≥ 2^5200, exp(1/6000 * (log k)^2) ≤ Green14.W 3 k`.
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

theorem cao_explicit (k : ℕ) (hk : 2^5200 ≤ k) :
    ∃ N : ℕ, ¬ Forces N k ∧
      Real.exp (1/6000 * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ ((N + 1 : ℕ) : ℝ) := by
  sorry

theorem cao_quadratic_log_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, ¬ Forces N k ∧
        Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ ((N + 1 : ℕ) : ℝ) := by
  sorry

theorem cao_lower_bound : CaoLowerBound := by
  sorry

theorem erdos_721.lower_bound : HunterLowerBound := by
  sorry

theorem superpolynomial_lower :
    ∀ d : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∃ N : ℕ, ¬ Forces N k ∧ k ^ d < N + 1 := by
  sorry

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

theorem cao_W_explicit (k : ℕ) (hk : 2^5200 ≤ k) :
    Real.exp (1/6000 * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ (Green14.W 3 k : ℝ) := by
  sorry

theorem cao_W_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      Real.exp (c * (Real.log (k : ℝ)) ^ (2 : ℕ)) ≤ (Green14.W 3 k : ℝ) := by
  sorry

end Erdos721
