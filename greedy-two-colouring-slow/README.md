# Greedy and slow

**A conjecture of Cowen on two-colourings of graphs**

[Read the note (3 pages)](Greedy-and-Slow.pdf) · [Editable source](greedy-and-slow.typ) · [По-русски](RU.md)

Colour the vertices of a graph with two colours. As long as some vertex has more neighbours of its own colour than of the other colour, recolour a vertex for which this excess is largest. R. Cowen conjectured that this greedy algorithm takes O(n) steps for every initial colouring of every graph with n vertices. This is Problem 19.5 of the 19th British Combinatorial Conference.

## Results

1. **The conjecture is false.** This follows from a theorem of [Papp and Wattenhofer](https://doi.org/10.4230/LIPIcs.ISAAC.2019.43) (2019) on the same process under the name "minority process": for every ε > 0 there are graphs with an initial colouring from which at least c·n^(2−ε) steps are needed, whichever vertices with a positive excess are recoloured. There are never more than n²/4 steps. We have not seen this connection pointed out before.
2. **A simple explicit example.** For every odd k ≥ 1 there is a graph with 18k² − 4 vertices and an initial colouring from which every run of the greedy algorithm takes exactly 2k³ + 4k² − 2 steps, however ties are broken. This is more than n^(3/2)/39.
3. **One colour at the start.** The lower bound c·n^(2−ε) for the greedy algorithm also holds if all vertices have the same colour at the beginning.

This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/greedy.py` (about a second), which builds the explicit graphs and runs the algorithm with several rules for ties. The number of steps is always exactly the predicted one.

Code is under the MIT License, text under CC BY 4.0.
