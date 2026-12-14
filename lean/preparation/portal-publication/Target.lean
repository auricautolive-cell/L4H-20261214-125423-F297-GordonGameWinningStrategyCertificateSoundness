import Mathlib

def gordonLegal {G : Type*} [DecidableEq G] (advance : G → G → G)
    (current : G) (visited used : Finset G) (step : G) : Prop :=
  step ∉ used ∧ advance current step ∉ visited

def gordonWins {G : Type*} [DecidableEq G] (advance : G → G → G) :
    ℕ → G → Finset G → Finset G → Prop
  | 0, _, _, _ => False
  | fuel + 1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        ¬ gordonWins advance fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFirstWins {G : Type*} [Fintype G] [DecidableEq G]
    (advance : G → G → G) (identity : G) : Prop :=
  gordonWins advance (Fintype.card G) identity {identity} ∅

def gordonCertificate {G : Type*} [DecidableEq G] (advance : G → G → G)
    (chooseStep : ℕ → G → Finset G → Finset G → G) :
    Bool → ℕ → G → Finset G → Finset G → Prop
  | winnerToMove, 0, current, visited, used =>
      winnerToMove = false ∧ ∀ step, ¬ gordonLegal advance current visited used step
  | true, fuel + 1, current, visited, used =>
      let step := chooseStep (fuel + 1) current visited used
      gordonLegal advance current visited used step ∧
        gordonCertificate advance chooseStep false fuel (advance current step)
          (insert (advance current step) visited) (insert step used)
  | false, fuel + 1, current, visited, used =>
      ∀ step, gordonLegal advance current visited used step →
        gordonCertificate advance chooseStep true fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (advance : Fin n → Fin n → Fin n)
    (strategy : ℕ → Fin n → Finset (Fin n) → Finset (Fin n) → Fin n)
    (fuel : ℕ) (winnerToMove : Bool) (current : Fin n) (visited used : Finset (Fin n)),
    gordonCertificate advance strategy winnerToMove fuel current visited used →
      ∀ evaluationDepth ≥ fuel,
        (gordonWins advance evaluationDepth current visited used ↔ winnerToMove = true)
