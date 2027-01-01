# Rebuilding the research map

Run `node atlas/build.mjs --preview` in a local copy with Node.js 22 or later. Open `docs/index.html`. The graph and its code are embedded in the page. Local links open files in the tree. External library references use the exact Mathlib revision in the manifest.

After committing the sources, `node atlas/build.mjs` produces a site for GitHub Pages with links pinned to the research commit. The research arrows describe mathematical connections. Only the Lean view reads formal imports. Anonymous points carry no theorem or priority claim.
