---
title: Write your own document
---

# Write your own document

A Galileo document is a plain text file whose name ends in `.md`. You write ordinary Markdown, and the math in it is
live. Press **Edit text** above to see how this page is written.

## A calculation

Start a line with three backticks and the word `galileo`, write your code, and close with three backticks:

````
```galileo
side = 3;
area = side^2
```
````

It becomes a block that readers can change:

```galileo
side = 3;
area = side^2
```

The document runs from top to bottom, and a block can use everything defined above it. A line that ends in `;` shows
no result.

## A result inside a sentence

Write `{= area}` in the text, and the value takes its place: a square with side {= side} has area {= area}. Any
expression works, such as `{= round(eval(sqrt(area + 1)), 3)}`, which gives {= round(eval(sqrt(area + 1)), 3)}.

Names that are set further down work as well. The sentence then shows their value at the end of the document.

## Hiding the code

Write `galileo hide` after the backticks to show only the result. Readers can still open the code.

```galileo hide
plot(x^2, x, 0, 2*side)
```

## Formulas, tables and pictures

Put a formula between dollar signs: `$a^2 + b^2 = c^2$` gives $a^2 + b^2 = c^2$. Tables, lists, links and pictures are
written as in any Markdown file. HTML tags are shown as text.

## Settings

The lines between the two `---` at the top are optional. `title` names the browser tab. `explain: brief` shows
Galileo's short explanation under every result.

## Sharing it

* **Copy link** puts the whole document in the link itself. Nothing is uploaded.
* **Download** saves the `.md` file, with your changes.
* A file that is public on GitHub opens with **Open a link**: paste its address there, then copy the address of this
  page to share it.
