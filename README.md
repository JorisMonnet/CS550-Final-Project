# CS-550 Final project Group X: 

## Decidability in the Hyperreals: Formal Verification of Non-Standard Analysis

Anas Himmi,
Joris Monnet, 
Ching Hei Mok

## Compile commands

### Stainless : 

```
stainless --compact src/scala/Polynomial.scala src/scala/HyperReal.scala src/scala/HyperRealProperties.scala src/scala/DerivativeTests.scala
```

### Lisa :

```
cd src/lisa
scala-cli . --main-class HyperRealTheorems
scala-cli . --main-class HyperRealDefinitions
```

## Project structure

The project code is organized as follows:

- `src/lisa/`: Lisa formalization
  - `HyperRealDefinitions.scala`: Signature, axioms, basic theorems
  - `HyperRealTheorems.scala`: Main theorem proofs

- `src/scala/`: Scala/Stainless implementation
  - `Polynomial.scala`: Polynomial arithmetic
  - `HyperReal.scala`: Hyperreal type and operations
  - `HyperRealProperties.scala`: Verified properties
  - `DerivativeTests.scala`: Derivative verification
  - `Main.scala`: Interactive demonstration