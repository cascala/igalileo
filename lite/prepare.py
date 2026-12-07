#!/usr/bin/env python3
"""Prepare the web site's content from examples/.

  python3 lite/prepare.py <contents-dir> <lessons.json>

* copies the notebooks to <contents-dir> for JupyterLite, with multi-line output
  data joined into strings (JupyterLite's table of contents expects strings);
* writes the playground's lessons (markdown and code cells) to <lessons.json>.
"""
import html
import json, os, pathlib, re, shutil, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# the lessons live in the private repository cascala/galileo-content (GALILEO_CONTENT)
EXAMPLES = pathlib.Path(os.environ.get("GALILEO_CONTENT", ROOT.parent / "galileo-content")) / "examples"

GROUPS = [
    ("tour", "A quick tour of Galileo",
     "How Galileo works: exact answers, digits with eval, simplify, exact and numeric math side by side, then a quick look at calculus, plots and matrices; and an optional look ahead at what Galileo can solve.",
     ["galileo-tour", "what-galileo-can-solve"]),
    ("geometry-tour", "Differential geometry tour",
     "A short tour of curves, surfaces, curvature and geodesics, with a glimpse of physics.",
     ["differential-geometry-tour"]),
    ("foundations", "Foundations",
     "Nine lessons: arithmetic, algebra, functions and graphs, polynomials, trigonometry, complex numbers, calculus, differential equations and conic sections.", None),
    ("linear-algebra", "Linear algebra",
     "Nine lessons: vectors and matrices, elimination and LU, vector spaces, determinants, least squares and QR, eigenvalues, symmetric matrices and Cholesky, the SVD, and the matrix exponential with the Jordan form.", None),
    ("differential-equations", "Differential equations",
     "Eight lessons: slope fields and separable equations, linear equations, oscillations and resonance, Laplace transforms with switches and hammer blows, the phase plane, series solutions, Fourier series, and the heat and wave equations.", None),
    ("statistics", "Probability and statistics",
     "Eight lessons: describing data, probability by counting and simulation, discrete and continuous distributions, the central limit theorem, confidence intervals, hypothesis tests, and regression.", None),
    ("multivariable", "Multivariable calculus",
     "Seven lessons: contour maps, gradients, optimization and Lagrange multipliers, multiple integrals and the bell curve, vector fields, and the theorems of Green, Stokes and Gauss.", None),
    ("complex-analysis", "Complex analysis",
     "Eight lessons: pictures of complex functions, analytic functions, contour integrals, Cauchy's theorem, Taylor and Laurent series, residues, real integrals by residues, and conformal maps with the flow around a wing.", None),
    ("number-theory", "Number theory",
     "Primes, factoring large numbers, algebraic factoring and hunting for identities, modular arithmetic, the cryptography built on them, a lab that searches for new factoring algorithms, and the number field sieve.", None),
    ("graphs", "Graphs and networks",
     "Three lessons: Euler's bridges and tours, shortest routes, spanning trees, flows and matchings, then scheduling by coloring, PageRank, the rise of the Medici and random graphs.", None),
    ("random-processes", "Random processes",
     "Three lessons: Markov chains and the gambler's ruin, random walks and Brownian motion, then noisy differential equations, option prices and the phase transition of a magnet.", None),
    ("finance", "Finance and economics",
     "Sixteen lessons: supply and demand, growth and business cycles, interest and present value, the dividend discount model, bond duration and convexity, Brownian motion and Itô's lemma, convexity corrections, correlated prices with Cholesky, portfolios with value at risk, options and hedging, interest-rate models, credit risk, real market data, the econometrics of returns, games and auctions, and utility with the Kelly criterion.", None),
    ("pde", "Partial differential equations",
     "Three lessons: how a rod cools and why simulations can explode, waves on a guitar string and its overtones, then steady temperatures, soap films and membranes.", None),
    ("variations", "Calculus of variations",
     "Three lessons: the fastest slide and the cycloid, hanging chains and soap films, and the principle of least action from Newton's law to the chaotic double pendulum.", None),
    ("group-theory", "Group theory",
     "Eleven lessons: symmetry, cyclic groups, permutations and Lagrange's theorem, groups as objects, rings and finite fields, Galois theory and quaternions, counting with symmetry, polynomials over finite fields, ruler and compass, error-correcting codes, and matrix groups with SU(3) and the quark model.", None),
    ("chaos", "Chaos and fractals",
     "Three lessons: the logistic map, bifurcations and the Lorenz butterfly, the Mandelbrot set and Julia sets, then the double pendulum with Lyapunov exponents, Poincaré sections and a map of flip times.", None),
    ("mechanics", "Mechanics",
     "Seven lessons: Newton's laws with units and air drag, energy and rockets, rotation and the spinning top, orbits and the three-body problem, Lagrangian and Hamiltonian mechanics with the double pendulum, and rotating frames with Foucault's pendulum.", None),
    ("waves", "Oscillations and waves",
     "Seven lessons: the harmonic oscillator and resonance, coupled oscillators and normal modes, strings and Fourier series, sound and the Fourier transform, dispersion and wave packets, interference and diffraction of light, and geometric optics with the rainbow.", None),
    ("thermodynamics", "Heat and thermodynamics",
     "Seven lessons: heat, work and the first law, engines and the second law, entropy, counting states, the Boltzmann distribution, phase transitions with a simulated magnet, and quantum statistics from starlight to white dwarfs.", None),
    ("electromagnetism", "Electricity and magnetism",
     "Seven lessons: electric fields and Coulomb's law, Gauss's law and potentials, currents and circuits, magnetic fields and motors, induction and transformers, Maxwell's equations and the speed of light, and radiation with the blue sky.", None),
    ("quantum", "Quantum mechanics",
     "Seven lessons: photons and Bohr's atom, wavefunctions and the particle in a box, tunneling and alpha decay, the harmonic oscillator, angular momentum and spin with MRI, the hydrogen atom and the periodic table, and qubits with Bell's inequality.", None),
    ("special-relativity", "Special relativity",
     "Seven lessons: slow clocks and short rulers, Lorentz transformations and spacetime diagrams, E = mc² against measured electron speeds, collisions and the Higgs bump, electric and magnetic fields as one field, rockets at 1 g and the twin paradox, and the road to general relativity.", None),
    ("power-systems", "Electric power systems",
     "Ten lessons: phasors and reactive power, three-phase systems, transformers and per unit, transmission lines, street cables with rooftop solar, power flow, faults, rotor-angle stability, frequency control with low inertia, and economic dispatch with nodal prices.", None),
    ("control-and-signals", "Control and signal processing",
     "Ten lessons: transfer functions, poles and zeros, Bode plots, feedback and the root locus, Nyquist and stability margins, PID tuning and windup, state space with observers and the optimal regulator, sampling and the z-transform, digital filters, and the FFT.", None),
    ("kinetics", "Reaction rates and equilibrium",
     "Nine lessons: moles and balanced equations, rate laws, rate laws from measured data, temperature and the Arrhenius equation, reaction mechanisms, enzymes, chemical equilibrium, acids, bases and buffers, and stiff and oscillating reactions.", None),
    ("structures", "Structural engineering",
     "Nine lessons: loads and equilibrium, trusses by joints and by the stiffness method, shear and moment diagrams, beam deflection, steel sections and stresses, column buckling, vibration modes of buildings and footbridges, and earthquake response with response spectra.", None),
    ("data-analysis", "Real data analysis",
     "Eight lessons on real, openly licensed data: opening and cleaning messy files, group statistics with confidence intervals and tests, regression and Simpson's paradox, the Mauna Loa CO2 record, global temperature against CO2, World Bank population and income, and an 86,000-row airports file.", None),
    ("numerical-methods", "Numerical methods",
     "Seven lessons: floating-point numbers and rounding error, bisection and Newton's method, linear systems and the condition number, interpolation and splines, least-squares fitting, numerical derivatives and integrals, and differential equations step by step, stiff ones included.", None),
    ("optimization", "Optimization",
     "Eight lessons on the best decision within limits, solved exactly: a workshop's production plan, shadow prices and duality, the cheapest diet, shipping from warehouses to stores, shortest paths and maximum flows, staff rosters and project schedules, whole-number decisions by branch and bound, and curved objectives from fitting to placing a depot.", None),
    ("papers", "Reading research papers",
     "Recent papers built from the ground up: quantum gravity from the null cone (arXiv:2611.34924), from black hole entropy to causal diamonds, focusing and the clock states.", None),
    ("discovery", "Discovering physical laws",
     "Four lessons that find Kepler's and Newton's laws in planet data, then the term Einstein added for Mercury.", None),
    ("differential-geometry", "Differential geometry",
     "Seven lessons from curves to the Riemann tensor, drawn in interactive 3D.", None),
    ("general-relativity", "General relativity",
     "For the adventurous, after differential geometry: nine lessons from flat spacetime to black holes, gravitational waves and the age of the universe.", None),
]

# Paths that are not lessons: the playground still opens them by their link (#lesson/<id>),
# but the lessons index, the landing page, the lesson pages, the search and the sitemap leave
# them out, and so does the notebook file tree. The quantum gravity notebook is the full
# version of a classic paper page.
HIDDEN = {"papers"}

# The lessons index, in the order it is shown: sections (fields), each with groups of paths
# ordered from basic to advanced. A path missing here is listed at the end of Mathematics
# with a warning, so give every new path a place (and an entry in PATHS below).
SECTIONS = [
    ("start", "Start here", [
        (None, ["tour", "foundations"])]),
    ("math", "Mathematics", [
        ("Analysis", ["multivariable", "differential-equations", "chaos", "complex-analysis", "pde", "variations"]),
        ("Algebra", ["linear-algebra", "group-theory"]),
        ("Probability and statistics", ["statistics", "random-processes"]),
        ("Number theory and discrete math", ["number-theory", "graphs"]),
        ("Geometry", ["geometry-tour", "differential-geometry"])]),
    ("methods", "Methods and data", [
        (None, ["data-analysis", "numerical-methods", "optimization"])]),
    ("physics", "Physics", [
        (None, ["mechanics", "waves", "thermodynamics", "electromagnetism", "special-relativity", "quantum", "discovery", "general-relativity"])]),
    ("chemistry", "Chemistry", [
        (None, ["kinetics"])]),
    ("engineering", "Engineering", [
        (None, ["power-systems", "control-and-signals", "structures"])]),
    ("finance", "Finance", [
        (None, ["finance"])]),
]

# Per path: level, the paths to finish first, and what you can do at the end.
PATHS = {
    "foundations": ("Foundations", ["tour"], "Work out algebra, trigonometry, complex numbers, calculus and differential equations, exactly or in digits."),
    "tour": ("Foundations", [], "Know how Galileo works out answers: exact by default, digits with eval, and both side by side."),
    "multivariable": ("Foundations", ["foundations"], "Find maxima with gradients and Lagrange multipliers, integrate over regions, and use Green, Stokes and Gauss."),
    "differential-equations": ("Foundations", ["foundations"], "Solve and draw first- and second-order equations, use Laplace transforms and read a phase plane."),
    "chaos": ("Foundations", ["foundations"], "Draw bifurcation diagrams, the Lorenz attractor and the Mandelbrot set, and measure chaos in a double pendulum with Lyapunov exponents and Poincaré sections."),
    "complex-analysis": ("Intermediate", ["multivariable"], "Evaluate real integrals with residues and map flows with conformal maps."),
    "pde": ("Intermediate", ["differential-equations"], "Simulate heat and waves without blowing up, and solve for steady temperatures and membranes."),
    "variations": ("Intermediate", ["multivariable", "differential-equations"], "Find the curves that minimize time or energy, and derive equations of motion from least action."),
    "linear-algebra": ("Foundations", ["foundations"], "Solve linear systems, compute eigenvalues and the SVD, and fit data by least squares."),
    "group-theory": ("Intermediate", ["linear-algebra"], "Compute with groups, finite fields and Galois groups, count with symmetry and build error-correcting codes."),
    "statistics": ("Foundations", ["foundations"], "Summarize data, simulate chance, build confidence intervals, test hypotheses and fit regressions."),
    "random-processes": ("Intermediate", ["statistics", "linear-algebra"], "Model Markov chains, random walks and noisy differential equations."),
    "number-theory": ("Foundations", ["foundations"], "Factor large numbers, compute modulo n and see how RSA and Diffie-Hellman keep secrets."),
    "graphs": ("Foundations", ["foundations"], "Find shortest routes, spanning trees, flows, colorings and PageRank in a network."),
    "geometry-tour": ("Intermediate", ["multivariable"], "See metrics, curvature and geodesics in one short tour."),
    "differential-geometry": ("Advanced", ["multivariable", "linear-algebra"], "Compute the curvature of curves and surfaces, geodesics and the Riemann tensor."),
    "data-analysis": ("Foundations", ["statistics"], "Load and clean real data files, compare groups, fit and check models, and work fast with tables of tens of thousands of rows."),
    "numerical-methods": ("Intermediate", ["linear-algebra", "differential-equations"], "Solve, fit, integrate and simulate with floats, and check every answer against exact arithmetic."),
    "optimization": ("Intermediate", ["linear-algebra"], "Plan production, diets, shipping, rosters and projects as linear and integer programs, and read the prices hidden in every answer."),
    "mechanics": ("Foundations", ["foundations"], "Solve motion with forces, energy, rotation and orbits, then with Lagrangians and Hamiltonians."),
    "waves": ("Foundations", ["differential-equations"], "Analyze oscillators, normal modes, sound spectra, interference and lenses."),
    "thermodynamics": ("Foundations", ["mechanics"], "Compute engine efficiencies, entropy changes, Boltzmann populations, phase diagrams and the spectrum of starlight."),
    "electromagnetism": ("Intermediate", ["mechanics", "multivariable"], "Compute and draw electric and magnetic fields, solve circuits, and derive light from Maxwell's equations."),
    "special-relativity": ("Intermediate", ["mechanics"], "Compute time dilation, Lorentz transformations, particle energies, collision thresholds and journeys at 1 g."),
    "quantum": ("Intermediate", ["linear-algebra", "differential-equations"], "Find energy levels and wavefunctions as matrix eigenvectors, watch tunneling, and compute spins, atoms and entangled qubits."),
    "discovery": ("Foundations", ["foundations"], "Recover Kepler's and Newton's laws from planet data, and find the term Mercury needs."),
    "general-relativity": ("Advanced", ["differential-geometry", "mechanics"], "Compute black holes, orbits, light bending, GPS clocks, gravitational waves and the age of the universe."),
    "kinetics": ("Intermediate", ["differential-equations"], "Compute concentrations over time, fit rate laws to data, and work out equilibria, pH and titration curves."),
    "power-systems": ("Intermediate", ["foundations", "linear-algebra"], "Compute AC power, run a power flow, analyze faults and stability, and price electricity by location."),
    "control-and-signals": ("Intermediate", ["differential-equations", "linear-algebra"], "Design and tune feedback controllers with poles, Bode and Nyquist plots and state space, and filter and analyze sampled signals."),
    "structures": ("Intermediate", ["mechanics", "linear-algebra"], "Compute forces, deflections, stresses, buckling loads, vibration modes and earthquake forces in trusses, beams, columns and buildings."),
    "finance": ("Foundations", ["foundations", "statistics"], "Value bonds, stocks and options, model risk and correlation, and build portfolios."),
}


def text(src):
    return "".join(src) if isinstance(src, list) else src


def copy_contents(dest):
    dest = pathlib.Path(dest)
    if dest.exists():
        shutil.rmtree(dest)
    for nb in sorted(EXAMPLES.rglob("*")):
        rel = nb.relative_to(EXAMPLES)
        if rel.parts[0] in ("src", *HIDDEN) or nb.is_dir() or nb.name.startswith("."):
            continue
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        if nb.suffix == ".ipynb":
            d = json.loads(nb.read_text())
            for c in d["cells"]:
                for o in c.get("outputs", []):
                    for k, v in o.get("data", {}).items():
                        if isinstance(v, list) and not k.endswith("json"):
                            o["data"][k] = "".join(v)
            out.write_text(json.dumps(d, ensure_ascii=False))
        else:
            shutil.copy(nb, out)


BAD = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")


def check_controls():
    """Fail the build on control characters in any notebook: in markdown they
    are a LaTeX backslash lost to a string escape ("\\bmod" -> backspace + "mod")."""
    bad = []
    for nb in sorted(EXAMPLES.rglob("*.ipynb")):
        for i, c in enumerate(json.loads(nb.read_text())["cells"]):
            parts = [text(c["source"])]
            for o in c.get("outputs", []):
                parts += [text(o.get("text", ""))] + [text(v) for k, v in o.get("data", {}).items() if k.startswith("text/")]
            for part in parts:
                m = BAD.search(part)
                if m:
                    bad.append(f"{nb.relative_to(EXAMPLES)} cell {i + 1}: {m.group()!r} near {part[max(0, m.start() - 30):m.end() + 10]!r}")
    if bad:
        sys.exit("control characters in notebooks:\n  " + "\n  ".join(bad))


SAVED = ROOT / "site" / "playground" / "saved"


def saved_outputs(cell):
    """A code cell's results as stored in the notebook, in the playground's output format.
    A plot keeps only its SVG picture (the interactive version appears when the cell runs)."""
    outs, err = [], None
    for o in cell.get("outputs", []):
        kind = o.get("output_type")
        if kind == "stream":
            outs.append({"text": text(o.get("text", ""))})
        elif kind == "error":
            err = {"ename": o.get("ename", ""), "evalue": o.get("evalue", "")}
        elif kind in ("display_data", "execute_result"):
            data = {k: text(v) for k, v in o.get("data", {}).items() if not k.endswith("json")}
            if "image/svg+xml" not in data and "application/vnd.plotly.v1+json" in o.get("data", {}):
                v = o["data"]["application/vnd.plotly.v1+json"]
                data["application/vnd.plotly.v1+json"] = v if isinstance(v, str) else json.dumps(v)
            if "image/svg+xml" in data:
                data = {k: v for k, v in data.items() if k in ("image/svg+xml", "text/plain")}
            out = {"data": data}
            if (o.get("metadata") or {}).get("galileo", {}).get("notes"):
                out["notes"] = True
            outs.append(out)
    res = {"outputs": outs}
    if err:
        res["error"] = err
    return res


def lesson(path, lesson_id):
    nb = json.loads(path.read_text())
    cells, title, saved = [], None, []
    for c in nb["cells"]:
        s = text(c["source"]).strip("\n")
        if not s:
            continue
        if c["cell_type"] == "markdown":
            if title is None:
                m = re.search(r"^#\s+(.+)$", s, re.M)
                if m:
                    title = m.group(1).strip()
            cells.append({"t": "md", "s": s})
        elif c["cell_type"] == "code":
            cells.append({"t": "code", "s": s})
            saved.append(saved_outputs(c))
    out_file = SAVED / f"{lesson_id}.json"
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(json.dumps(saved, ensure_ascii=False, separators=(",", ":")))
    title = title or lesson_id
    # "Differential geometry 1: Curves" -> "Curves"
    title = re.sub(r"^[A-Z][A-Za-z ]{2,40} \d+:\s*", "", title)
    out = {"id": lesson_id, "title": title, "cells": cells}
    # data files beside the notebook that its code names, e.g. read("penguins.csv"):
    # the playground fetches them from the JupyterLite contents (lab/files/...) before the lesson runs
    code = "\n".join(c["s"] for c in cells if c["t"] == "code")
    files = sorted(f.name for f in path.parent.iterdir() if f.is_file() and f.suffix not in (".ipynb", ".md")
                   and not f.name.startswith(".") and f'"{f.name}"' in code)
    if files:
        out["files"] = files
    return out


def lessons(dest):
    if SAVED.exists():
        shutil.rmtree(SAVED)
    found = {}
    for gid, gtitle, blurb, names in GROUPS:
        if names:
            items = [lesson(EXAMPLES / f"{n}.ipynb", n) for n in names]
        else:
            items = [lesson(p, f"{gid}/{p.stem}") for p in sorted((EXAMPLES / gid).glob("*.ipynb"))]
        if not items:
            continue
        level, prereqs, outcome = PATHS.get(gid, (None, [], None))
        found[gid] = {"id": gid, "title": gtitle, "blurb": blurb, "level": level, "outcome": outcome,
                      "prereqs": prereqs, "lessons": items}
    hidden = [found.pop(gid) for gid in list(found) if gid in HIDDEN]
    for g in found.values():
        g["prereqs"] = [q for q in g["prereqs"] if q in found]
    placed = {g for _, _, subs in SECTIONS for _, ids in subs for g in ids}
    stray = [g for g in found if g not in placed]
    if stray:
        print("prepare.py: paths without a place in SECTIONS, listed under Mathematics:", ", ".join(stray), file=sys.stderr)
    groups, fields = [], []
    for fid, ftitle, subs in SECTIONS:
        out = []
        for k, (stitle, ids) in enumerate(subs):
            ids = [g for g in ids if g in found] + (stray if fid == "math" and k == len(subs) - 1 else [])
            if ids:
                out.append({"title": stitle, "paths": ids})
                for g in ids:
                    found[g]["field"] = fid
                    groups.append(found[g])
        if out:
            fields.append({"id": fid, "title": ftitle, "groups": out})
    pathlib.Path(dest).write_text(json.dumps({"fields": fields, "groups": groups, "hidden": hidden}, ensure_ascii=False, separators=(",", ":")))
    landing(fields, groups)


def landing(fields, groups):
    """Writes the learning paths into the landing page: the data its star chart draws
    (one band per field, one constellation per path, one star per lesson) and a plain list
    with a link per lesson, grouped by field."""
    index = ROOT / "site" / "index.html"
    page = index.read_text()
    start, end = "<!-- paths:start -->", "<!-- paths:end -->"
    if start not in page:
        return
    byid = {g["id"]: g for g in groups}
    out, cols = [], []
    for f in fields:
        paths = [byid[i] for sub in f["groups"] for i in sub["paths"]]
        out.append({"id": f["id"], "title": f["title"], "paths": [
            {"id": g["id"], "title": g["title"], "blurb": g["blurb"], "level": g["level"],
             "outcome": g["outcome"], "prereqs": [[byid[q]["title"], q] for q in g["prereqs"]],
             "lessons": [[l["title"], l["id"]] for l in g["lessons"]]} for g in paths]})
        blocks = "".join(
            f'<div><b>{html.escape(g["title"])}</b>'
            + "".join(f'<a href="playground/#lesson/{l["id"]}">{html.escape(l["title"])}</a>' for l in g["lessons"])
            + "</div>" for g in paths)
        n = sum(len(g["lessons"]) for g in paths)
        count = f'{len(paths)} paths, {n} lessons' if len(paths) > 1 else f'{n} lesson' + ("s" if n > 1 else "")
        cols.append(f'<details{" open" if f["id"] == "start" else ""}><summary>{html.escape(f["title"])} '
                    f'<small>{count}</small></summary><div class="cols">{blocks}</div></details>')
    data = json.dumps(out, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    block = (start + "\n"
             f'    <script type="application/json" id="paths">{data}</script>\n'
             '    <details class="alllessons"><summary>All lessons as a list</summary>\n'
             '      ' + "".join(cols) + "\n"
             "    </details>\n    " + end)
    a, b = page.index(start), page.index(end) + len(end)
    index.write_text(page[:a] + block + page[b:])


if __name__ == "__main__":
    check_controls()
    copy_contents(sys.argv[1])
    lessons(sys.argv[2])
