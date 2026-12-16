# The Open Problem: the bar server, its watch page and the Galileo engine (wasm) it runs checks in.
#   docker build -f bar/Dockerfile --build-context galileo=../galileo -t cascala/openproblem .
FROM rust:1-slim-bookworm AS engine
RUN rustup target add wasm32-unknown-unknown
COPY --from=galileo . /galileo
WORKDIR /galileo
RUN cargo build --release --target wasm32-unknown-unknown --lib

FROM node:22-bookworm-slim
WORKDIR /bar
COPY bar/*.mjs ./
COPY bar/public ./public
COPY site/fonts ./public/fonts
COPY site/logo.svg ./public/logo.svg
COPY --from=engine /galileo/target/wasm32-unknown-unknown/release/galileo_rs.wasm ./public/galileo.wasm
ENV NODE_ENV=production PORT=8080
USER node
EXPOSE 8080
CMD ["node", "server.mjs"]
